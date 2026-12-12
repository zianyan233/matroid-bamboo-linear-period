"""Exact regression tests, independent column and height checks."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations, product
from random import Random
import json

from circle import pack, schedule

if not __debug__:
    raise SystemExit("Assertions are required.")


def linear(cols, p=2):
    # Exact prime-field elimination; integer representation of columns.
    def ind(I):
        B = {}
        for i in sorted(I):
            u = list(cols[i])
            for j in sorted(B):
                u = [(a-u[j]*b) % p for a, b in zip(u, B[j])]
            j = next((t for t, a in enumerate(u) if a), None)
            if j is None:
                return False
            B[j] = [(a*pow(u[j], -1, p)) % p for a in u]
        return True
    return ind


def stress(scale=1):
    rng = Random(142)
    out = Counter()
    st = Counter()
    for rep in range(35*scale):
        p = (2, 3, 5)[rep % 3]
        m, r = rng.randrange(2, 8), rng.randrange(1, 6)
        M = [tuple(rng.randrange(p) for _ in range(r)) for _ in range(m)]
        ind = linear(M, p)
        support = [frozenset(J) for k in range(r+1)
                   for J in combinations(range(m), k) if ind(J)]
        full = [S for S in support if len(S) == len(support[-1])]
        decomp = [rng.choice(full) for _ in range(rng.randrange(1, 10))]
        # Include huge coprime coefficients and zero/unit rates.
        b = 55 if rep % 11 == 0 else 7
        weights = [rng.randrange(1, 1 << b) for _ in decomp]
        D = sum(weights)
        lens = [sum(t for t, S in zip(weights, decomp) if i in S) for i in range(m)]
        starts = pack(ind, D, lens, st)
        for x in (starts + [(s+v) % D for s, v in zip(starts, lens)]):
            S = {i for i in range(m) if (starts[i] <= x < starts[i]+lens[i]
                 or starts[i] <= D+x < starts[i]+lens[i])}
            assert frozenset(S) in support
        g = [F(v,D) for v in lens]
        plan = schedule(ind, g, st, short_grid=True)
        age = [0]*m
        for S in plan+plan:
            assert S in support
            for i, rate in enumerate(g):
                age[i] += 1
                assert rate*age[i] < 2
                if i in S:
                    age[i] = 0
        assert all(not v or any(i in S for S in plan) for i, v in enumerate(lens))
        out["linear"] += 1
        out["max_input_bits"] = max(out["max_input_bits"], D.bit_length())
        out["daily_checks"] += 2*len(plan)
    return out, st


def uniform():
    out = Counter()
    st = Counter()
    for m in range(1, 5):
        for D in range(1, 5):
            for v in product(range(D+1), repeat=m):
                r = (sum(v)+D-1)//D
                a = pack(lambda I: len(I) <= r, D, v, st)
                slots = [set() for _ in range(D)]
                for i in range(m):
                    for j in range(v[i]):
                        slots[(a[i]+j) % D].add(i)
                assert all(len(S) <= r for S in slots)
                out["all_uniform"] += 1
    return out, st


def direct():
    # Tiny and almost-unit rates, compulsory elements, loops, and the
    # non-representable Vamos matroid (sparse paving presentation).
    triples = []
    triples.append((lambda _: True, []))
    triples.append((lambda I: I <= {1}, [F(0), F(1), F(0)]))
    triples.append((lambda I: len(I) <= 1, [F(1,2), F(1,2)]))
    triples.append((lambda I: len(I) <= 1, [F(1, 2**250), 1-F(3, 2**250), F(2, 2**250)]))
    bad = {frozenset((2*i,2*i+1,2*j,2*j+1)) for i,j in combinations(range(4),2) if (i,j)!=(2,3)}
    triples.append((lambda I: len(I) < 4 or (len(I) == 4 and I not in bad), [F(1,2)]*8))
    stats = Counter()
    total = 0
    for ind, rates in triples:
        plan = schedule(ind, rates, stats)
        assert 0 < len(plan) <= 200*len(rates)+1
        for S in plan:
            assert ind(S)
        for i, g in enumerate(rates):
            if not g:
                continue
            hits = [t for t,S in enumerate(plan) if i in S]
            assert hits
            gaps = [b-a for a,b in zip(hits,hits[1:]+[hits[0]+len(plan)])]
            assert g*max(gaps) < 2
            assert (hits[0]+1)*g < 2
        total += len(plan)
    stats['period_slots'] = total
    stats['instances'] = len(triples)
    return stats


if __name__ == "__main__":
    a, c = stress()
    b, d = uniform()
    print(json.dumps(dict(linear=a, uniform=b, scaled=c+d, primary=direct()), sort_keys=True, indent=2))

