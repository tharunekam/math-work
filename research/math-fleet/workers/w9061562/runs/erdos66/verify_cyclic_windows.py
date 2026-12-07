"""Exact small-instance checks for both carries and the monotone window reduction."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
from verify_parabolas import coefficients, find_h, legendre


def residues(p, k, h, width):
    square = p*p
    inverse = pow(square % k, -1, k)
    result = []
    for tag in range(k):
        for x in range(p):
            base = x*x*pow(h+tag, -1, p) % p
            for shift in range(width):
                lower = x+p*((base+shift) % p)
                result.append(lower+square*((tag-lower)*inverse % k))
    assert len(set(result)) == len(result)
    return result


def half_sums(left, right, modulus):
    lo = [0]*modulus
    hi = [0]*modulus
    for x in left:
        for y in right:
            s = x+y
            if s < modulus:
                lo[s] += 1
            else:
                hi[s-modulus] += 1
    return lo, hi


def replay(p, k, widths):
    m = k*p*p
    _, h, coeff = find_h(p, k)
    symbols = [legendre(i,p) for i in range(p)]
    selected = {a: residues(p,k,h,a) for a in set(widths)}
    halves = {}
    max_inner = 0
    for a in selected:
        for b in selected:
            lo, hi = half_sums(selected[a], selected[b], m)
            halves[a,b] = (lo,hi)
            for r in range(m):
                t = r%k
                v,u = divmod(r%(p*p),p)
                complete = 0
                for d in range(a):
                    for e in range(b):
                        complete += k+sum(coeff[s]*symbols[((2*h+s)*(v-d-e)-u*u)%p]
                                          for s in (t,t+k))
                correction = abs(lo[r]+hi[r]-complete)
                assert correction <= 4*k*min(a,b)
                assert abs(lo[r]+hi[r]-k*a*b) <= 2*max(abs(c) for c in coeff)*a*b+4*k*min(a,b)
                max_inner = max(max_inner,correction)
    full = [i*m+d for i,a in enumerate(widths) for d in selected[a]]
    window_end = len(widths)*m-1
    direct = [0]*(window_end+1)
    for x in full:
        for y in full:
            if x+y < len(direct):
                direct[x+y] += 1
    top_lo,top_hi = halves[widths[0],widths[0]]
    max_outer = 0
    for n, actual in enumerate(direct):
        q,r = divmod(n,m)
        reconstructed = sum(halves[widths[i],widths[q-i]][0][r] for i in range(q+1))
        reconstructed += sum(halves[widths[i],widths[q-1-i]][1][r] for i in range(q))
        assert actual == reconstructed
        ideal = sum(sum(half[r] for half in halves[widths[i],widths[q-i]]) for i in range(q+1))
        correction = abs(actual-ideal)
        assert correction <= top_lo[r]+top_hi[r]
        max_outer = max(max_outer,correction)
    return dict(p=p,K=k,H=h,widths=widths,residues_per_width=m,integer_targets=len(direct),
                ordered_pairs_examined=len(full)**2,max_inner_carry=max_inner,max_outer_carry=max_outer)


if __name__ == "__main__":
    cases = [replay(11,3,[3,2,2,1,1]), replay(17,3,[4,3,2,2,1,1]),
             replay(23,5,[3,3,2,2,1,1])]
    print(json.dumps(dict(script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),cases=cases),indent=2))
