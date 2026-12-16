"""With CUDD: the cross-check of `e5_crosscheck.py` on a production BDD package.

The same netlists (imported from `e5_crosscheck.py`, so gate for gate as in
Lean) are simulated with CUDD 3.0.0 through the `dd` bindings
(`dd.cudd`, pinned in `experiments/requirements.txt`), with the variable
order `cin, a0, b0, a1, b1, ...` fixed (dynamic reordering off). Every gate is
one CUDD call: `&`, `|`, `^`, `~` or `ite` for the multiplexer. CUDD differs
from the in-house package in the ways a real tool does: complement edges,
specialised AND/XOR recursions, and a persistent, lossy computed table shared
by all gates.

Checks (asserted), per width n:
  1. every adder's output BDDs equal those of the in-house package
     (compared as complement-free ROBDDs, node by node);
  2. the exact sizes of the Lean proofs: `|s_i| = 3i + 5`, `|c_i| = 3i + 4`,
     and `|s_i| = 3i + 3`, `|c_i| = 3i + 2` without carry-in; sizes are counted without
     complement edges, as in Lean;
  3. CUDD's work, counted as computed-table insertions (one per
     non-terminal recursion that is not a cache hit), is at most the
     closed-form bound proved in Lean (with K = 1).
Measured besides: wall-clock time of the simulation, cache lookups, peak
live nodes, and the size with complement edges (what CUDD stores).

Usage: .venv/bin/python experiments/e5_cudd.py [max_log2_n] [out_dir]
"""

from __future__ import annotations

import csv
import math
import os
import sys
import time
import warnings

import dd.cudd as cudd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e5_crosscheck as e5  # noqa: E402

sys.setrecursionlimit(100_000)
warnings.filterwarnings("ignore", message=".*statistics.*")


class CuddSim:
    """The `Sim` interface of `e5_crosscheck.py` on a fresh CUDD manager."""

    def __init__(self, n: int):
        self.n = n
        m = cudd.BDD()
        m.configure(reordering=False)
        m.declare(*[f"v{i}" for i in range(2 * n + 1)])
        self.m = m
        self.gates = 0

    def false(self):
        return self.m.false

    def cin(self):
        return self.m.var("v0")

    def a(self, k: int):
        return self.m.var(f"v{2 * k + 1}")

    def b(self, k: int):
        return self.m.var(f"v{2 * k + 2}")

    def and_(self, x, y):
        self.gates += 1
        return x & y

    def or_(self, x, y):
        self.gates += 1
        return x | y

    def xor(self, x, y):
        self.gates += 1
        return self.m.apply("xor", x, y)

    def not_(self, x):
        self.gates += 1
        return ~x

    def mux(self, s, x, y):
        """`y` if `s`, else `x`."""
        self.gates += 1
        return self.m.ite(s, y, x)


class Walker:
    """Complement-free view of CUDD nodes: the ROBDD of the Lean model."""

    def __init__(self, m):
        self.m = m
        self.true, self.false = m.true, m.false

    def children(self, u):
        lo, hi = u.low, u.high
        if u.negated:
            lo, hi = ~lo, ~hi
        return lo, hi

    def size(self, f) -> int:
        seen = set()
        stack = [f]
        while stack:
            u = stack.pop()
            if u == self.true or u == self.false:
                continue
            key = int(u)
            if key in seen:
                continue
            seen.add(key)
            stack.extend(self.children(u))
        return len(seen)

    def signature(self, f) -> tuple:
        """Same canonical form as `e5_crosscheck.signature`."""
        order: dict[int, int] = {}
        out: list[tuple] = []

        def go(u):
            if u == self.false:
                return -1
            if u == self.true:
                return -2
            key = int(u)
            if key in order:
                return order[key]
            c0, c1 = self.children(u)
            lo, hi = go(c0), go(c1)
            order[key] = len(out)
            out.append((u.level, lo, hi))
            return order[key]

        root = go(f)
        return (root, tuple(out))


def reference(n: int, k: int):
    """Output signatures of the in-house package: RCA, and serial without cin."""
    sim = e5.Sim(n)
    sums, cout = e5.rca(sim)
    with_cin = tuple(e5.signature(sim.bdd, s) for s in sums) + (e5.signature(sim.bdd, cout),)
    sim = e5.Sim(n)
    sums, cout = e5.cla_nc(sim, e5.network("Serial", n, k))
    no_cin = tuple(e5.signature(sim.bdd, s) for s in sums) + (e5.signature(sim.bdd, cout),)
    return with_cin, no_cin


def run(name: str, k: int, nc: bool):
    n = 2 ** k
    sim = CuddSim(n)
    m = sim.m
    st0 = m.statistics()
    t0 = time.perf_counter()
    if nc and name == "RCA":
        sums, cout = e5.rca_nc(sim)
    elif nc and name == "CoSA":
        sums, cout = e5.cosa(sim, k, nc=True)
    elif nc:
        sums, cout = e5.cla_nc(sim, e5.network(name, n, k))
    elif name == "RCA":
        sums, cout = e5.rca(sim)
    elif name == "CoSA":
        sums, cout = e5.cosa(sim, k)
    else:
        sums, cout, _ = e5.cla(sim, e5.network(name, n, k))
    dt = time.perf_counter() - t0
    st = m.statistics()
    steps = int(st["cache_insertions"] - st0["cache_insertions"])
    w = Walker(m)
    # Check 2: exact sizes, complement-free.
    if nc:
        for i, s in enumerate(sums):
            assert w.size(s) == 3 * i + 3, (name, n, i)
        assert w.size(cout) == 3 * (n - 1) + 2, (name, n)
    else:
        for i, s in enumerate(sums):
            assert w.size(s) == 3 * i + 5, (name, n, i)
        assert w.size(cout) == 3 * (n - 1) + 4, (name, n)
    sig = tuple(w.signature(s) for s in sums) + (w.signature(cout),)
    # Check 3: CUDD's work within the Lean bound.
    bound = e5.proved_nc(name, n, k) if nc else e5.proved_bound(name, n, k)
    assert steps <= bound, (name, n, steps, bound)
    row = dict(adder=name + (" (no cin)" if nc else ""), n=n, gates=sim.gates,
               cudd_steps=steps, cache_lookups=int(st["cache_lookups"] - st0["cache_lookups"]),
               peak_live_nodes=int(st["peak_live_nodes"]),
               cout_size_complement_edges=len(cout), proved=bound,
               seconds=round(dt, 4))
    return row, sig


def main():
    max_k = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    out_dir = sys.argv[2] if len(sys.argv) > 2 else "experiments/out"
    os.makedirs(out_dir, exist_ok=True)
    rows = []
    for k in range(2, max_k + 1):
        n = 2 ** k
        ref, ref_nc = reference(n, k)
        for name in e5.ADDERS:
            row, sig = run(name, k, nc=False)
            assert sig == ref, (name, n)  # check 1
            rows.append(row)
            print(row, flush=True)
        for name in e5.NC_ADDERS:
            row, sig = run(name, k, nc=True)
            assert sig == ref_nc, (name, n)  # check 1
            rows.append(row)
            print(row, flush=True)
    path = os.path.join(out_dir, "e5_cudd.csv")
    with open(path, "w", newline="") as fh:
        wr = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        wr.writeheader()
        wr.writerows(rows)
    print("wrote", path)
    for name in e5.ADDERS + [a + " (no cin)" for a in e5.NC_ADDERS]:
        rs = [r for r in rows if r["adder"] == name]
        if len(rs) >= 2:
            r1, r2 = rs[-2], rs[-1]
            e = lambda key: math.log(r2[key] / r1[key]) / math.log(r2["n"] / r1["n"])
            print(f"{name:22s} slope: steps {e('cudd_steps'):.2f}, seconds {e('seconds'):.2f}"
                  f", steps/proved {r2['cudd_steps'] / r2['proved']:.3f}")


if __name__ == "__main__":
    import threading
    threading.stack_size(512 * 1024 * 1024)  # deep recursion at n = 1024
    t = threading.Thread(target=main)
    t.start()
    t.join()
