from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, gcd
import json


def sums_ok(row,h):
    sums=[sum(x) for x in combinations_with_replacement(row,h)]
    assert len(sums)==len(set(sums))
    return len(sums)


def donor(q,h):
    radix=h*q+1
    sites=[sum((pow(t,k,q))*radix**(k-1) for k in range(1,h+1))
           for t in range(q)]
    height=max(sites)
    shift=(h+1)*(height+1)
    return sorted(shift+x for x in sites)


def test(h,qs):
    donors=[donor(q,h) for q in qs]
    row=[0,1]
    chunks=[]
    mods=[]
    for j,plain in enumerate(donors):
        floor=max(h*max(row)+1,max(donors[min(j+1,len(donors)-1)])+1)
        old=mods[-1] if mods else 1
        stride=factorial(j+5)*old
        w=stride*(1+floor//stride)+1
        assert w>floor and gcd(w,old)==1
        mods.append(w)
        chunks.append([w*x for x in plain])
        assert min(chunks[-1])>max(row)
        row.extend(chunks[-1])
    residues=0; window_pairs=0
    for j in range(len(chunks)-1):
        w=mods[j]
        before=[0,1]+sum(chunks[:j],[])
        for leave in range(len(before)+1):
            for later in range(len(chunks[j+1])+1):
                residual=before[leave:]+chunks[j+1][:later]
                counts=Counter(v%w for v in residual)
                assert max(counts.values(),default=0)<=2
                residues+=len(residual)
                window_pairs+=1
    return {'order':h,'donor_sizes':qs,'sites':len(row),'verified_h_sums':sums_ok(row,h),
            'residual_windows':window_pairs,'residue_slots':residues,'terminal_modulus':str(mods[-1])}

def vector_separation():
    # Small explicit signed test. The three direction vectors themselves have a relation.
    plain=[[1,4,13],[2,9,23],[3,10,27]]
    mod=[101,10007,10000019]
    directions=[(1,0),(0,1),(1,1)]
    modes=[(j,sign*x*u,sign*x*v) for j,row in enumerate(plain)
           for x in row for u,v in directions for sign in (-1,1)]
    cols=zero=top_cancel=0
    for k in (1,2,3,4):
        for xs in combinations_with_replacement(modes,k):
            subtotal=[[0,0] for j in range(3)]
            for j,x,y in xs:
                subtotal[j][0]+=x
                subtotal[j][1]+=y
            out=[sum(mod[j]*subtotal[j][i] for j in range(3)) for i in range(2)]
            surviving=[j for j in range(3) if any(subtotal[j])]
            cols+=1
            if not surviving:
                assert out==[0,0]
                zero+=1
                continue
            j=surviving[-1]
            assert 2*max(map(abs,out)) >= mod[j]
            top_cancel+=int(j<max(x[0] for x in xs))
    assert top_cancel>0
    return {'signed_vector_patterns':cols,'exact_zero':zero,
            'highest_selected_block_cancelled_with_nonzero_output':top_cancel}


print(json.dumps({'separation':vector_separation(),'examples':[test(2,[3,5,11,17]),test(3,[5,7,11,17]),test(4,[5,7,11])],
                  'test_scope':'Prime-field moment-curve bare donors, exact integer B_h and every residual-window modulus test.'},indent=2))
