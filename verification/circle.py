"""Integral matroid circle packing and linear-period bamboo schedules.
All ground sets are numbered from zero; the sole combinatorial input is an
independence predicate on frozensets. Requires an admissible instance.
"""
from fractions import Fraction as F
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions are required.")


def arcs_at(L, a, w, j):
    return frozenset(i for i in range(len(a)) if (j-a[i]) % L < w[i])


def cuts(L, a, w):
    return sorted({0, *(a[i] % L for i in range(len(a))),
                   *((a[i]+w[i]) % L for i in range(len(a)))})


def check(ind, L, a, w):
    assert all(0 <= s < L for s in a) and all(0 <= v <= L for v in w)
    assert all(ind(arcs_at(L, a, w, j)) for j in cuts(L, a, w))


def increase(ind, L, w, a, e, stat, dense=False):
    """One extra slot at the right endpoint of e, possibly after shifts."""
    m = len(w)
    stat["increments"] += 1

    def open_arc(s, i):
        x = (s[i]+w[i]) % L
        return ind(arcs_at(L, s, w, x) | {i})

    def insert(s):
        for x in cuts(L, s, w):
            if ind(arcs_at(L, s, w, x) | {e}):
                s = s.copy()
                s[e] = x
                return s

    def finish(s):
        w[e] += 1
        check(ind, L, s, w)
        return s

    def shift(s, i):
        z = s.copy()
        z[i] = (z[i]+1) % L
        return z

    W = {i for i in range(m) if w[i]}
    chain = [a.copy()]
    while True:
        s = chain[-1]
        if not w[e]:
            z = insert(s)
            if z is not None:
                return finish(z)
        elif open_arc(s, e):
            return finish(s)
        u = next((i for i in sorted(W-{e}) if open_arc(s, i)), None)
        if u is None:
            break
        W.remove(u)
        chain.append(shift(s, u))
        stat["stage_shifts"] += 1
    assert w[e] and e in W and sum(w[i] for i in W) % L == 0
    stat["rigid_stalls"] += 1

    # Until an endpoint of W becomes available, the successive full
    # rotations are feasible. Endpoint availability changes only at a
    # coincidence of a W end and an outside endpoint, with either phase.
    events = {0}
    for i in W:
        for j in range(m):
            if j not in W and w[j]:
                for offset in (0, 1):
                    for d in (0, w[j]):
                        events.add((a[j]+offset+d-a[i]-w[i]) % L)
    for h in (range(L) if dense else sorted(events)):
        for old in reversed(chain):
            s = [((a[i]+h) % L if i in W else old[i]) for i in range(m)]
            stat["charts_checked"] += 1
            check(ind, L, s, w)
            T = W.copy()
            while True:
                if open_arc(s, e):
                    stat["max_turn"] = max(stat["max_turn"], h)
                    return finish(s)
                u = next((i for i in sorted(T-{e}) if open_arc(s, i)), None)
                if u is None:
                    assert T == W
                    break
                T.remove(u)
                s = shift(s, u)
                stat["inner_shifts"] += 1
    raise ValueError("No augmentation: check rank inequalities.")


def pack(ind, D, lengths, stat=None):
    """Pack even when D is written in binary. Precondition w(X)<=D*r(X)."""
    if stat is None:
        stat = Counter()
    m = len(lengths)
    q = 2*m+1
    assert D > 0 and all(0 <= v <= D for v in lengths)
    w, a, L = [0]*m, [0]*m, q
    while L <= 2*m*q*D:
        L *= 2
        a = [2*x for x in a]
        w = [2*x for x in w]
        targets = [max(0, 1+q*((L*v//D-q-1)//q)) for v in lengths]
        for e, t in enumerate(targets):
            assert 0 <= t-w[e] <= 4*q
            for _ in range(t-w[e]):
                a = increase(ind, L, w, a, e, stat)
        stat["stages"] += 1
        check(ind, L, a, w)

    # With step L/D the offset is u/D for u in [0,L). The number of
    # samples in any one arc is constant on half-open offset cells.
    candidates = {0, *((D*x) % L for x in cuts(L, a, w))}
    for u in sorted(candidates):
        first = [(D*x-u+L-1)//L for x in a]
        end = [(D*(x+y)-u+L-1)//L for x, y in zip(a, w)]
        if all(y-x == z for x, y, z in zip(first, end, lengths)):
            out = [x % D for x in first]
            check(ind, D, out, lengths)
            return out
    raise AssertionError("No good sample offset")


def schedule(ind, rates, stat=None, *, short_grid=False):
    """List of daily cuts, repeated indefinitely, with pre-cut height <2."""
    if stat is None:
        stat = Counter()
    rates = list(rates)
    if any(isinstance(x, float) for x in rates):
        raise TypeError("Use exact rates, e.g., Fraction(1, 3).")
    g = list(map(F, rates))
    assert all(0 <= h <= 1 for h in g)
    unit = frozenset(i for i, x in enumerate(g) if x == 1)
    pos = [i for i, x in enumerate(g) if 0 < x < 1]
    assert ind(unit)
    if not pos:
        return [unit]

    def contracted(I):
        return ind(unit | {pos[i] for i in I})

    b, D = 1, 2
    while D < 100*len(pos):
        b, D = D, b+D
    w = [-(-97*D*g[i] // 100) for i in pos]
    if short_grid:
        # Alternative via the weighted packing algorithm, without padding.
        a = pack(contracted, D, w, stat)
    else:
        # Direct theorem: Q*F_s slots, all requested lengths 1 mod Q.
        q = 2*len(pos)+1
        targets = [q*v+1 for v in w]
        a, w = [0]*len(pos), [0]*len(pos)
        L = q*D
        for i, target in enumerate(targets):
            for _ in range(target):
                a = increase(contracted, L, w, a, i, stat, dense=True)
        assert w == targets and all(v < L for v in w)
        b *= q
    L = D if short_grid else q*D
    ans = [unit | {pos[i] for i in arcs_at(L, a, w, b*t)} for t in range(D)]
    assert all(ind(X) for X in ans)
    return ans

