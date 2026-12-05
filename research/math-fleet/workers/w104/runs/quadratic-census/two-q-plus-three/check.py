"""Exhaust every base-coordinate pair for x -> x N(x)^2 in GF(2^(2m))."""
import json
from collections import Counter
from pathlib import Path

def field(m):
    q = 1 << m
    for poly in range(q + 1, 2*q, 2):
        exp = []
        x = 1
        for _ in range(q-1):
            exp.append(x)
            x <<= 1
            if x & q:
                x ^= poly
            if x == 1:
                break
        if len(exp) == q-1:
            break
    assert len(set(exp)) == q-1 and x == 1
    log = [0]*q
    for i, x in enumerate(exp):
        log[x] = i
    exp *= 2
    def mul(x,y):
        return exp[log[x]+log[y]] if x and y else 0
    sq = [mul(x,x) for x in range(q)]
    tr = []
    for b in range(q):
        s, x = 0, b
        for _ in range(m):
            s ^= x
            x = sq[x]
        assert x == b and s in (0, 1)
        tr.append(s)
    return q, poly, mul, sq, tr, exp, log

def census(m):
    q, poly, mul, sq, tr, exp, log = field(m)
    eta = tr.index(1)
    t_slices = [[] for _ in range(q)]
    for b in range(q):
        t_slices[mul(b,sq[b^1])].append(b)
    uniformity = heavy_pair_count = eligible = triple_count = double_heavy = pair_checks = 0
    hist = Counter()
    witness = None
    for t, group in enumerate(t_slices):
        if not group:
            hist[0] += q
            continue
        if len(group) == 3:
            triple_count += 1
            double_heavy += sum(tr[b^1]==0 for b in group) >= 2
        centers, total = [], [0]*q
        for b in group:
            # Compute each pair's full derivative in the quadratic extension,
            # using N(A+b theta) = A²+Ab+eta b², theta²+theta=eta.
            rows, imag = set(), set()
            shift = mul(eta,sq[b])
            for a in range(0,q,2):
                a1 = a^1
                n = sq[a] ^ mul(a,b) ^ shift
                n1 = sq[a1] ^ mul(a1,b) ^ shift
                u, v = sq[n], sq[n1]
                real = mul(a,u) ^ mul(a1,v)
                if m<=7 or a==0:
                    imag.add(mul(b,u)^mul(b,v))
                rows.add(real)
                total[real]+=2
            assert imag=={t}
            assert len(rows)*(4 if b != 1 and tr[b^1]==0 else 2)==q
            if b not in (0,1) and tr[b]==tr[exp[q-1-log[b]]]==m%2:
                eligible += 1
                assert len(group)==3
            centers.append(rows)
        if t and len(group)>1:
            for i, a in enumerate(group):
                for j in range(i+1,len(group)):
                    b=group[j]
                    overlap=len(centers[i]&centers[j])
                    assert overlap == len(centers[i])*len(centers[j])//q and overlap>0
                    pair_checks += 1
                    heavy_pair_count += tr[a^1]==tr[b^1]==0
        best = max(total)
        if best>uniformity:
            uniformity=best
            witness=dict(real=total.index(best),imaginary=t)
        hist.update(total)
    assert sum(hist.values()) == q*q
    assert sum(k*v for k,v in hist.items()) == q*q
    return dict(m=m,primitive_polynomial=hex(poly),eta=eta,permitted_heavy_B=eligible,nonzero_split_t=triple_count,split_t_with_two_heavy=double_heavy,transverse_pairs_checked=pair_checks,heavy_pairs=heavy_pair_count,uniformity=uniformity,witness=witness,distribution=dict(sorted(hist.items())))
if __name__=="__main__":
    output=Path(__file__).with_name('check.json')
    rows=[]
    for m in range(4,13):
        row=census(m)
        rows.append(row)
        output.write_text(json.dumps(rows,indent=2)+'\n')
        print(m,row['uniformity'],row['permitted_heavy_B'],row['transverse_pairs_checked'],flush=True)
