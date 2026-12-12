"""All labelled matroids up to four points, and all admissible one-step
states on circles of length at most four, up to simultaneous rotation.
No randomization or external solver. The structural test uses bitmasks;
only the solver invocation uses the interval implementation.
"""
from collections import Counter
from itertools import product
import json
from circle import increase

if not __debug__:
    raise SystemExit("Run without -O.")


def matroids(n):
    U = list(range(2**n))
    low = [tuple(b ^ (1 << i) for i in range(n) if b >> i & 1) for b in U]
    for mask in range(1, 1 << len(U), 2):
        if any(mask >> b & 1 and any(not (mask >> v & 1) for v in low[b])
               for b in U):
            continue
        I = [b for b in U if mask >> b & 1]
        if any(not any(mask >> (x | (1 << i)) & 1 for i in range(n)
                       if (y & ~x) >> i & 1)
               for x in I for y in I if x.bit_count() < y.bit_count()):
            continue
        yield set(I), [max(y.bit_count() for y in I if not (y & ~x)) for x in U]


def labels(n, D, a, w):
    A = [0]*D
    for i in range(n):
        for t in range(w[i]):
            assert not A[(a[i]+t)%D] & (1 << i)
            A[(a[i]+t)%D] |= 1 << i
    return A


def audit(n):
    raw = list(matroids(n))
    assert len(raw) == (1,2,5,16,68)[n]
    results = Counter(matroids=len(raw))
    counters = [Counter(),Counter()]
    for D in range(1,5):
        for w in product(range(D),repeat=n):
            active = sum(1 << i for i in range(n) if w[i])
            first = active & -active
            units = [sum(w[i] for i in range(n) if b >> i & 1) for b in range(2**n)]
            roots = [e for e in range(n)
                     if all(units[b] % D for b in range(1,2**n)
                            if not ((b >> e) & 1 or b & ~active))]
            candidates = []
            for I, rank in raw:
                R = [e for e in roots if all(units[b] + ((b >> e) & 1) <= D*rank[b]
                                             for b in range(2**n))]
                if R:
                    candidates.append((I, R))
            choices = [range(D) if w[i] and (1 << i) != first else (0,) for i in range(n)]
            for a in product(*choices):
                cols = labels(n,D,a,w)
                for I,R in candidates:
                    if not all(c in I for c in cols):
                        continue
                    def ind(S):
                        return sum(1 << i for i in S) in I
                    for e in R:
                        results['rooted_states'] += 1
                        views = []
                        for dense in (False,True):
                            v = list(w)
                            x = increase(ind,D,v,list(a),e,counters[int(dense)],dense=dense)
                            assert tuple(v) == tuple(t+(i==e) for i,t in enumerate(w))
                            solution = labels(n,D,x,v)
                            assert all(s in I for s in solution)
                            views.append(solution)
                        assert views[0] == views[1]
    assert counters[1]['rigid_stalls'] == counters[0]['rigid_stalls']
    results['rigid_stalls'] = counters[1]['rigid_stalls']
    results['stage_shifts'] = counters[1]['stage_shifts']
    results['inner_shifts'] = counters[1]['inner_shifts']
    return results


if __name__ == '__main__':
    print(json.dumps([audit(n) for n in range(1,5)],sort_keys=True,indent=2))

