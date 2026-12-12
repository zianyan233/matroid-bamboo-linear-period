"""Exact supplemental tests: cyclic gap bounds and difference-bound lifting.

The Frank--Tardos reduction is cited, not implemented here. We exercise the
recovery step on all small arrangements with sign-compatible target widths.
"""
from collections import Counter
from itertools import product
import json

if not __debug__:
    raise SystemExit("Use assertions.")


def jump():
    f = [0,1]
    for _ in range(25):
        f.append(sum(f[-2:]))
    tests = Counter()
    for s in range(3,24):
        d, stride = f[s], f[s-1]
        for k in range(3,s+1):
            c = f[s-k+2]
            pixels = sorted(j*stride % d for j in range(f[k]))
            gaps = [b-a for a,b in zip(pixels,pixels[1:]+[pixels[0]+d])]
            assert min(gaps) >= 1 and max(gaps) <= c
            assert 50*f[k+1]*(c-1) < 97*d
            tests['pairs'] += 1
            tests['positions'] += len(pixels)
    return tests


def transport(d, start, w, D, W, *, force=None):
    """Rebuild starts for (D,W) preserving a weak circular endpoint order."""
    n = len(w)
    # Relative offsets in new coordinates: node n is the anchor.
    marks = [(0,n,0), (d,n,D)]
    for i,(a,k,l) in enumerate(zip(start,w,W)):
        wraps, end = divmod(a+k,d)
        marks += [(a,i,0), (end,i,l-wraps*D)]
    # x_i+c <= x_j+b  gives x_i <= x_j+b-c.
    edges = [(j,i,b-c) for p,i,c in marks for q,j,b in marks if p<=q]
    if force is not None:
        edges.append((force,n,-D))
    dist = [0]*(n+1)
    for _ in range(n):
        for v,u,l in edges:
            dist[u] = min(dist[u],dist[v]+l)
    assert all(dist[u] <= dist[v]+l for v,u,l in edges)
    out = [d-dist[n] for d in dist[:-1]]
    assert all(0<=a<=D for a in out)
    return tuple(a%D for a in out), int(D in out)


def configs(d, a, w):
    # All half-open states, including the first and last nonempty pieces.
    probes = {0,d-1}
    for i,t in enumerate(a):
        probes.update((t,(t+w[i])%d))
    return {tuple(i for i,s in enumerate(a) if (j-s)%d < w[i]) for j in probes}


def recovery():
    stats = Counter()
    for d in range(1,6):
        for w in product(range(d+1),repeat=3):
            # Normal cases plus lengths 0,d; variations avoid reliance on
            # an endpoint always being represented strictly inside [0,D).
            for a in product(range(d),repeat=3):
                old = configs(d,a,w)
                for r in (1,2**140+1):
                    D = d*r
                    W = tuple(v*r for v in w)
                    b, boundary = transport(d,a,w,D,W)
                    new = configs(D,b,W)
                    assert new.issubset(old)
                    stats['roundtrips'] += 1
                    stats['collapsed_charts'] += int(len(new)<len(old))
                    stats['starts_at_D'] += boundary
    # Non-proportional inputs preserving signs through norm 10(n+1)^2+1.
    # The smallest positive absolute old sum with small coefficients is
    # at least one; perturbing a scaled vector by a single unit is then
    # harmless when no small relation uses the changed coordinate.
    for a in product((0,2,400,997,10**6-1),repeat=3):
        d = 10**6
        # mod 1000, no <=160 relation has nonzero last coefficient.
        w = (3000,7000,8001)
        D = d*200
        W = (600000,1400000,1600201)
        b, boundary = transport(d,a,w,D,W)
        assert configs(D,b,W) <= configs(d,a,w)
        stats['nonradial'] += 1
        stats['starts_at_D'] += boundary
    # A genuine interior old start maps to D. A new integer slot 0
    # represents the old right limit after the collapsed suffix.
    b, boundary = transport(4,(3,),(2,),8,(4,),force=0)
    assert boundary and b == (0,) and configs(8,b,(4,)) <= configs(4,(3,),(2,))
    stats['starts_at_D'] += boundary
    return stats


if __name__ == '__main__':
    print(json.dumps(dict(jump=jump(),transport=recovery()),sort_keys=True,indent=2))

