"""Empirical cross-check of the Lean cost bounds.

Symbolic simulation of the adders formalised in `PfvAdders/Adder/`, with
a small instrumented ROBDD package (unique table, `ite` with a computed
table, Brace-Rudell-Bryant 1990). The netlists mirror the Lean definitions
gate for gate (`rcaGates`, `cosaGates`, `claGates` with `sklansky`,
`koggeStone`, `brentKung`, `ladnerFischer 1`, `serialPrefix`), with the same
variable order
`cin, a0, b0, a1, b1, ...`. The adder without carry-in of Mahzoon and Drechsler (ATS 2021)
(`ncGates`, `CLANoCin.lean`) runs with all five networks, and the RCA and
CoSA without carry-in (`NoCin.lean`) as well, as "<adder> (no cin)".

For every gate we record
  * `steps`: the recursive `ite` calls that are neither terminal cases nor
    computed-table hits (fresh table per gate). This is the work the cost
    model `IteCost` bounds by `K * |F||G||H|`.
  * `weight`: `|F||G||H|` with terminals counted (`Gate.weight` in Lean).
For the prefix networks we also record the published accounting
(ATS 2021 / ISDCS 2023): each node `∘` priced as one product `|G_u||P_u||G_l|`.

Checks (asserted):
  1. every adder computes the same output BDDs (canonical, so node identity);
  2. exact sizes `|s_i| = 3i + 5`, `|c_i| = 3i + 4` (Lean `theorem1_*`);
  3. `steps <= weight` for every gate, i.e. the cost model holds with K = 1;
  4. the total cost is at most the closed-form bounds proved in Lean: the
     best one (`proved`; for the CLA the exact-size bound of `SpanCost.lean`)
     and the coarser earlier one (`proved_uniform`: `cla_simCost_le`,
     `rca_simCost_le`, `cosa_simCost_le_pow`).
For the adders without carry-in, check 1 compares them with each other and
check 2 is replaced by `|s_i| = 3i + 3`, `|c_i| = 3i + 2` (`size_ncRcaSum`,
`size_ncRcaCarry`).

Usage: python3 experiments/e5_crosscheck.py [max_log2_n] [out_dir]
"""

from __future__ import annotations

import csv
import math
import os
import sys
import threading
import time

sys.setrecursionlimit(1_000_000)
threading.stack_size(512 * 1024 * 1024)


# ---------------------------------------------------------------------------
# A minimal ROBDD package
# ---------------------------------------------------------------------------

class BDD:
    def __init__(self, nvars: int):
        self.nvars = nvars
        self.var = [nvars, nvars]  # terminals 0 and 1 sit below all variables
        self.lo = [0, 1]
        self.hi = [0, 1]
        self.unique: dict[tuple[int, int, int], int] = {}
        self.steps = 0
        self._cache: dict[tuple[int, int, int], int] = {}

    def mk(self, v: int, lo: int, hi: int) -> int:
        if lo == hi:
            return lo
        key = (v, lo, hi)
        u = self.unique.get(key)
        if u is None:
            u = len(self.var)
            self.var.append(v)
            self.lo.append(lo)
            self.hi.append(hi)
            self.unique[key] = u
        return u

    def ithvar(self, i: int) -> int:
        return self.mk(i, 0, 1)

    def _ite(self, f: int, g: int, h: int) -> int:
        if f == 1:
            return g
        if f == 0:
            return h
        if g == h:
            return g
        if g == 1 and h == 0:
            return f
        key = (f, g, h)
        r = self._cache.get(key)
        if r is not None:
            return r
        self.steps += 1
        var = self.var
        v = min(var[f], var[g], var[h])
        f0, f1 = (self.lo[f], self.hi[f]) if var[f] == v else (f, f)
        g0, g1 = (self.lo[g], self.hi[g]) if var[g] == v else (g, g)
        h0, h1 = (self.lo[h], self.hi[h]) if var[h] == v else (h, h)
        r = self.mk(v, self._ite(f0, g0, h0), self._ite(f1, g1, h1))
        self._cache[key] = r
        return r

    def ite(self, f: int, g: int, h: int) -> tuple[int, int]:
        """One `ite` call with a fresh computed table; returns (result, steps)."""
        self._cache = {}
        s0 = self.steps
        r = self._ite(f, g, h)
        return r, self.steps - s0

    def size(self, f: int) -> int:
        """Internal nodes of the ROBDD of `f` (Lean `size`)."""
        seen = set()
        stack = [f]
        while stack:
            u = stack.pop()
            if u <= 1 or u in seen:
                continue
            seen.add(u)
            stack.append(self.lo[u])
            stack.append(self.hi[u])
        return len(seen)

    def nodes(self, f: int) -> int:
        return self.size(f) + 2


# ---------------------------------------------------------------------------
# Gates, as in `BDD/CostModel.lean`
# ---------------------------------------------------------------------------

class Sim:
    """Symbolic simulation: every gate is one `ite` call on its arguments."""

    def __init__(self, n: int):
        self.n = n
        self.bdd = BDD(2 * n + 1)
        self.steps = 0
        self.weight = 0
        self.gates = 0
        self._neg: dict[int, int] = {}

    def false(self) -> int:
        return 0

    def cin(self) -> int:
        return self.bdd.ithvar(0)

    def a(self, k: int) -> int:
        return self.bdd.ithvar(2 * k + 1)

    def b(self, k: int) -> int:
        return self.bdd.ithvar(2 * k + 2)

    def neg(self, y: int) -> int:
        # `bnot y` is an argument of the XOR `ite`, not a gate (as in Lean).
        r = self._neg.get(y)
        if r is None:
            self.bdd._cache = {}
            s0 = self.bdd.steps
            r = self.bdd._ite(y, 0, 1)
            self.bdd.steps = s0  # not charged: Lean's model has no separate NOT here
            self._neg[y] = r
        return r

    def _gate(self, F: int, G: int, H: int) -> int:
        bdd = self.bdd
        r, s = bdd.ite(F, G, H)
        w = bdd.nodes(F) * bdd.nodes(G) * bdd.nodes(H)
        assert s <= w, (s, w)  # check 3: the cost model with K = 1
        self.steps += s
        self.weight += w
        self.gates += 1
        return r

    def and_(self, x: int, y: int) -> int:
        return self._gate(x, y, 0)

    def or_(self, x: int, y: int) -> int:
        return self._gate(x, 1, y)

    def xor(self, x: int, y: int) -> int:
        return self._gate(x, self.neg(y), y)

    def not_(self, x: int) -> int:
        return self._gate(x, 0, 1)

    def mux(self, s: int, x: int, y: int) -> int:
        """`y` if `s`, else `x`."""
        return self._gate(s, y, x)


# ---------------------------------------------------------------------------
# Adders, mirroring the Lean definitions
# ---------------------------------------------------------------------------

def rca(sim: Sim):
    """`rcaGates`: PolyAdd's full adder per bit, XOR with the carry first."""
    c = sim.cin()
    sums = []
    for k in range(sim.n):
        a, b = sim.a(k), sim.b(k)
        ab = sim.and_(a, b)
        aob = sim.or_(a, b)
        t = sim.and_(c, aob)
        c_next = sim.or_(ab, t)
        x = sim.xor(a, b)
        sums.append(sim.xor(c, x))
        c = c_next
    return sums, c


def rca_nc(sim: Sim):
    """`ncRcaGates` (`NoCin.lean`): as `rca`, carry into bit 0 the constant 0."""
    c = sim.false()
    sums = []
    for k in range(sim.n):
        a, b = sim.a(k), sim.b(k)
        ab = sim.and_(a, b)
        aob = sim.or_(a, b)
        t = sim.and_(c, aob)
        c_next = sim.or_(ab, t)
        x = sim.xor(a, b)
        sums.append(sim.xor(c, x))
        c = c_next
    return sums, c


def cosa(sim: Sim, k: int, nc: bool = False):
    """`cosaGates k`, `n = 2^k`; with `nc`, `ncCosaGates` (`NoCin.lean`)."""
    assert sim.n == 2 ** k

    def block(j: int, l: int):
        if j == 0:
            a, b = sim.a(l), sim.b(l)
            x = sim.xor(a, b)
            nx = sim.not_(x)
            g = sim.and_(a, b)
            p = sim.or_(a, b)
            return {False: [x], True: [nx]}, {False: g, True: p}
        Ls, Lc = block(j - 1, l)
        Hs, Hc = block(j - 1, l + 2 ** (j - 1))
        sums, carries = {}, {}
        for c in (False, True):
            muxed = [sim.mux(Lc[c], Hs[False][t], Hs[True][t]) for t in range(2 ** (j - 1))]
            carries[c] = sim.mux(Lc[c], Hc[False], Hc[True])
            sums[c] = Ls[c] + muxed
        return sums, carries

    def nc_block(j: int):
        """The lowest block, carry-in 0 only: sums and carry."""
        if j == 0:
            a, b = sim.a(0), sim.b(0)
            return [sim.xor(a, b)], sim.and_(a, b)
        Ls, Lc = nc_block(j - 1)
        Hs, Hc = block(j - 1, 2 ** (j - 1))
        muxed = [sim.mux(Lc, Hs[False][t], Hs[True][t]) for t in range(2 ** (j - 1))]
        return Ls + muxed, sim.mux(Lc, Hc[False], Hc[True])

    if nc:
        return nc_block(k)
    S, Cc = block(k, 0)
    cin = sim.cin()
    sums = [sim.mux(cin, S[False][i], S[True][i]) for i in range(sim.n)]
    cout = sim.mux(cin, Cc[False], Cc[True])
    return sums, cout


def sklansky(j: int, b: int):
    if j == 0:
        return []
    h = 2 ** (j - 1)
    return sklansky(j - 1, b) + sklansky(j - 1, b + h) + [(b + h + t, b + h, b) for t in range(h)]


def kogge_stone(n: int, k: int):
    out = []
    for l in range(k):
        d = 2 ** l
        out += [(d + t, t + 1, max(0, t + 1 - d)) for t in range(max(0, n - d))]
    return out


def bk(j: int, b: int, s: int):
    if j == 0:
        return []
    h = 2 ** (j - 1)
    up = [(b + (2 * u + 2) * s - 1, b + (2 * u + 1) * s, b + 2 * u * s) for u in range(h)]
    down = [(b + (2 * v + 3) * s - 1, b + (2 * v + 2) * s, b) for v in range(h - 1)]
    return up + bk(j - 1, b, 2 * s) + down


def skl_s(j: int, b: int, s: int):
    """`sklS`: Sklansky on `2^j` blocks of `s` bits."""
    if j == 0:
        return []
    h = 2 ** (j - 1)
    return (skl_s(j - 1, b, s) + skl_s(j - 1, b + h * s, s)
            + [(b + (h + t + 1) * s - 1, b + h * s, b) for t in range(h)])


def lf(r: int, j: int, b: int, s: int):
    """`lf`: r Brent-Kung levels around a strided Sklansky core."""
    if r == 0:
        return skl_s(j, b, s)
    if j == 0:
        return []
    h = 2 ** (j - 1)
    up = [(b + (2 * u + 2) * s - 1, b + (2 * u + 1) * s, b + 2 * u * s) for u in range(h)]
    down = [(b + (2 * v + 3) * s - 1, b + (2 * v + 2) * s, b) for v in range(h - 1)]
    return up + lf(r - 1, j - 1, b, 2 * s) + down


def node_weight(nd) -> int:
    """`PNode.weight`."""
    hi, mid, lo = nd
    x, y = hi + 1 - mid, mid - lo
    return 18 * x * x + 54 * x * y + 30 * x + 30 * y + 14


def serial(n: int):
    return [(i + 1, i + 1, 0) for i in range(n - 1)]


def cla(sim: Sim, network):
    """`claGates n nodes`. Returns sums, carry out, and the published
    accounting `sum |G_u||P_u||G_l|` over the network's nodes."""
    n = sim.n
    bdd = getattr(sim, "bdd", None)  # None: skip the published accounting
    A = {}
    for k in range(n):
        a, b = sim.a(k), sim.b(k)
        A[(k, k)] = (sim.and_(a, b), sim.xor(a, b))
    published = 0
    for hi, mid, lo in network:
        if not (lo < mid <= hi):
            continue
        if (hi, mid) not in A or (mid - 1, lo) not in A:
            continue
        gu, pu = A[(hi, mid)]
        gl, pl = A[(mid - 1, lo)]
        if bdd is not None:
            published += bdd.nodes(gu) * bdd.nodes(pu) * bdd.nodes(gl)
        t = sim.and_(pu, gl)
        g = sim.or_(gu, t)
        p = sim.and_(pu, pl)
        A[(hi, lo)] = (g, p)
    cin = sim.cin()
    carries = []
    for i in range(n):
        G, P = A[(i, 0)]
        pc = sim.and_(P, cin)
        carries.append(sim.or_(G, pc))
    sums = []
    for i in range(n):
        ci = cin if i == 0 else carries[i - 1]
        # Lean's sum gate is `xor c (xor a b).eval`, carry first: the operand
        # is the function `a ⊕ b` computed by the leaf gate, so no new gate here.
        x = A[(i, i)][1]
        sums.append(sim.xor(ci, x))
    return sums, carries[-1], published


def cla_nc(sim: Sim, network):
    """`ncGates n nodes`: no carry-in, `s_i = c_{i-1} xor p_i`."""
    n = sim.n
    A = {}
    for k in range(n):
        a, b = sim.a(k), sim.b(k)
        A[(k, k)] = (sim.and_(a, b), sim.xor(a, b))
    for hi, mid, lo in network:
        if not (lo < mid <= hi):
            continue
        if (hi, mid) not in A or (mid - 1, lo) not in A:
            continue
        gu, pu = A[(hi, mid)]
        gl, pl = A[(mid - 1, lo)]
        t = sim.and_(pu, gl)
        g = sim.or_(gu, t)
        p = sim.and_(pu, pl)
        A[(hi, lo)] = (g, p)
    carries = [A[(i, 0)][0] for i in range(n)]
    sums = [sim.xor(sim.false() if i == 0 else carries[i - 1], A[(i, i)][1]) for i in range(n)]
    return sums, carries[-1]


def proved_nc(name: str, n: int, k: int) -> int:
    """Bounds for the adder without carry-in (`CLANoCin.lean`)."""
    if name == "RCA":  # rcaNc_simCost_le_exact
        return (123 * n ** 2 + 281 * n) // 2
    if name == "CoSA":  # cosaNc_simCost_le_exact
        return (48 * n ** 4 + 862 * n ** 3 + 5112 * n ** 2 + 4690 * k * n) // 70
    if name == "Serial":  # serialPrefix_nc_simCost_le
        return 80 * n ** 2 + 171 * n
    if name == "Brent-Kung":  # brentKung_nc_simCost_le
        return (27 * k * n ** 2 + 142 * n ** 2 + 60 * k * n + 154 * n) // 2
    if name == "Sklansky":  # sklansky_nc_simCost_le
        return (11 * n ** 3 + 157 * n ** 2 + 134 * n + 32 * k * n) // 2
    if name == "Kogge-Stone":  # koggeStone_nc_simCost_le_exact
        return (207 * n ** 3 + 1722 * n ** 2 + 294 * k * n + 612) // 21
    if name == "Ladner-Fischer":  # ladnerFischer_nc_simCost_le, n = 2^(i+r)
        r, i = LF_R, k - LF_R
        return (76 * n ** 2 + 134 * n + 204 * r * n ** 2
                + 4 ** r * (11 * 8 ** i + 81 * 4 ** i + 32 * i * 2 ** i)) // 2
    raise ValueError(name)


# ---------------------------------------------------------------------------
# Closed-form bounds proved in Lean (K = 1)
# ---------------------------------------------------------------------------

def proved_uniform(name: str, n: int, k: int) -> int | None:
    """The earlier, coarser bounds: uniform operand bound `6n+3` for the CLA
    (`cla_simCost_le` and its corollaries), worst-case operands per gate for
    RCA (`rca_simCost_le`) and per level for CoSA (`cosa_simCost_le_pow`)."""
    sq = 5 * (6 * n + 5) ** 2
    return {
        "RCA": 6 * n * 25 * (3 * n + 5),
        "CoSA": 1524 * 16 ** k,
        "Sklansky": n * (3 * k + 5) * sq,  # sklansky_simCost_le
        "Kogge-Stone": (3 * k + 5) * n * sq,  # koggeStone_simCost_le
        "Brent-Kung": 11 * n * sq,  # brentKung_simCost_le
        "Serial": 8 * n * sq,  # serialPrefix_simCost_le
    }.get(name)


LF_R = 1  # classic Ladner-Fischer


def proved_bound(name: str, n: int, k: int) -> int:
    """The best closed-form bound proved in Lean."""
    out = 6 * n ** 3 + 68 * n ** 2 + 134 * n  # cla_simCost_le_span, without the network
    if name == "RCA":
        return (123 * n ** 2 + 281 * n) // 2  # rca_simCost_le_exact
    if name == "CoSA":  # cosa_simCost_le_exact
        return (18 * n ** 4 + 428 * n ** 3 + 2353 * n ** 2 + 938 * k * n + 987 * n + 168) // 14
    if name == "Sklansky":  # sklansky_simCost_le_span
        return (23 * n ** 3 + 217 * n ** 2 + 268 * n + 32 * k * n) // 2
    if name == "Kogge-Stone":  # koggeStone_simCost_le_exact
        return (333 * n ** 3 + 2352 * n ** 2 + 294 * k * n + 1071 * n + 612) // 21
    if name == "Brent-Kung":  # brentKung_simCost_le_span
        return (12 * n ** 3 + 202 * n ** 2 + 288 * n + 27 * k * n ** 2 + 60 * k * n) // 2
    if name == "Ladner-Fischer":  # ladnerFischer_simCost_le_span, n = 2^(i+r)
        r, i = LF_R, k - LF_R
        return (2 * out + 204 * r * n ** 2
                + 4 ** r * (11 * 8 ** i + 81 * 4 ** i + 32 * i * 2 ** i)) // 2
    if name == "Serial":  # serialPrefix_simCost_le_span
        return 6 * n ** 3 + 110 * n ** 2 + 238 * n
    raise ValueError(name)


ADDERS = ["RCA", "CoSA", "Sklansky", "Kogge-Stone", "Brent-Kung", "Ladner-Fischer", "Serial"]
NC_ADDERS = ["RCA", "CoSA", "Serial", "Brent-Kung", "Sklansky", "Kogge-Stone", "Ladner-Fischer"]


def network(name: str, n: int, k: int):
    return {"Sklansky": lambda: sklansky(k, 0),
            "Kogge-Stone": lambda: kogge_stone(n, k),
            "Brent-Kung": lambda: bk(k, 0, 1),
            "Ladner-Fischer": lambda: lf(LF_R, k, 0, 1),
            "Serial": lambda: serial(n)}[name]()


def run_nc(name: str, k: int, ref):
    n = 2 ** k
    sim = Sim(n)
    t0 = time.time()
    net = None
    if name == "RCA":
        sums, cout = rca_nc(sim)
    elif name == "CoSA":
        sums, cout = cosa(sim, k, nc=True)
    else:
        net = network(name, n, k)
        sums, cout = cla_nc(sim, net)
    dt = time.time() - t0
    for i, s in enumerate(sums):  # size_ncRcaSum
        assert sim.bdd.size(s) == 3 * i + 3, (name, n, i)
    assert sim.bdd.size(cout) == 3 * (n - 1) + 2  # size_gen
    sig = tuple(signature(sim.bdd, s) for s in sums) + (signature(sim.bdd, cout),)
    if ref is not None:
        assert sig == ref, name
    if net is not None:
        span = 38 * n ** 2 + 67 * n + sum(node_weight(nd) for nd in net)
        assert sim.weight <= span, (name, n)  # nc_simCost_le_span
    bound = proved_nc(name, n, k)
    assert sim.steps <= bound and sim.weight <= bound, (name, n)
    return dict(adder=name + " (no cin)", n=n, gates=sim.gates, steps=sim.steps,
                weight=sim.weight, published=None, proved=bound, proved_uniform=None,
                seconds=round(dt, 2)), sig


def run_one(name: str, k: int, ref):
    n = 2 ** k
    sim = Sim(n)
    t0 = time.time()
    published = None
    if name == "RCA":
        sums, cout = rca(sim)
    elif name == "CoSA":
        sums, cout = cosa(sim, k)
    else:
        net = network(name, n, k)
        sums, cout, published = cla(sim, net)
        # The generic exact-size bound for this node list (cla_simCost_le_span).
        net_w = sum(node_weight(nd) for nd in net)
        if name == "Kogge-Stone":  # koggeStone_weight_exact
            assert 21 * net_w + 1743 * n == 207 * n ** 3 + 924 * n ** 2 + 294 * k * n + 612
        span = 6 * n ** 3 + 68 * n ** 2 + 134 * n + net_w
        assert sim.weight <= span, (name, n)
    dt = time.time() - t0
    # Check 2: exact sizes (Lean theorem1_sum / theorem1_carry).
    for i, s in enumerate(sums):
        assert sim.bdd.size(s) == 3 * i + 5, (name, n, i, sim.bdd.size(s))
    assert sim.bdd.size(cout) == 3 * (n - 1) + 4
    # Check 1: same functions as the RCA (canonical up to the manager, so
    # compare by structure: rebuild as a tuple signature).
    sig = tuple(signature(sim.bdd, s) for s in sums) + (signature(sim.bdd, cout),)
    if ref is not None:
        assert sig == ref, name
    bound = proved_bound(name, n, k)
    assert sim.steps <= bound and sim.weight <= bound, (name, n)  # check 4
    uni = proved_uniform(name, n, k)
    assert uni is None or sim.weight <= uni, (name, n)
    return dict(adder=name, n=n, gates=sim.gates, steps=sim.steps, weight=sim.weight,
                published=published, proved=bound, proved_uniform=uni,
                seconds=round(dt, 2)), sig


def signature(bdd: BDD, f: int) -> tuple:
    """A manager-independent canonical form of `f` (node list in DFS order)."""
    order = {}
    out = []

    def go(u):
        if u <= 1:
            return -1 - u
        if u in order:
            return order[u]
        lo, hi = go(bdd.lo[u]), go(bdd.hi[u])
        order[u] = len(out)
        out.append((bdd.var[u], lo, hi))
        return order[u]

    root = go(f)
    return (root, tuple(out))


def main():
    max_k = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    out_dir = sys.argv[2] if len(sys.argv) > 2 else "experiments/out"
    os.makedirs(out_dir, exist_ok=True)
    rows = []
    for k in range(2, max_k + 1):
        ref = None
        for name in ADDERS:
            row, sig = run_one(name, k, ref)
            if ref is None:
                ref = sig
            rows.append(row)
            print(row, flush=True)
        ref = None
        for name in NC_ADDERS:
            row, sig = run_nc(name, k, ref)
            if ref is None:
                ref = sig
            rows.append(row)
            print(row, flush=True)
    path = os.path.join(out_dir, "e5_results.csv")
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print("wrote", path)
    # Empirical exponents from the two largest widths.
    for name in ADDERS + [a + " (no cin)" for a in NC_ADDERS]:
        rs = [r for r in rows if r["adder"] == name]
        if len(rs) >= 2:
            r1, r2 = rs[-2], rs[-1]
            e = lambda key: math.log(r2[key] / r1[key]) / math.log(r2["n"] / r1["n"])
            pub = f", published {e('published'):.2f}" if r1["published"] else ""
            print(f"{name:22s} slope: steps {e('steps'):.2f}, weight {e('weight'):.2f}{pub}")


if __name__ == "__main__":
    t = threading.Thread(target=main)
    t.start()
    t.join()
