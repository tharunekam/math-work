"""Exact application of the published eight-cube profile price to m=683."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

DEN = 551690954352885760000000000
PRICES = (0, 10058419359232932362321920, 7628223411364673555005440,
          5231333966803988727726080, 3111597324906493351297024,
          795990013009983690506240, -1519617296885356020367360,
          -4761111426696104336424960, -6150832021065565879664640)
C = (735,534,333,177,66,0,0,105,345)
B = (40,30,20,11,4,0,0,5,16)
M4 = Fraction(-13,22400000000)
EPS = Fraction(529874002317,601295421440000000000)
EDGE = Fraction(1,250000000)
DELTA = Fraction(92993,500000000)
MIN = DELTA-M4-EPS-EDGE


def profiles(m):
    deg = [0]*9
    special = (1,2,3,4,7,8)

    def visit(i, budget_c, budget_b):
        if i < len(special):
            d = special[i]
            for count in range(1+min(budget_c//C[d], budget_b//B[d])):
                deg[d] = count
                yield from visit(i+1, budget_c-C[d]*count, budget_b-B[d]*count)
            return
        remaining = 128-sum(deg[d] for d in special)
        deg[6] = m-sum(d*deg[d] for d in special)-5*remaining
        deg[5] = remaining-deg[6]
        if min(deg[5:7]) >= 0:
            yield tuple(deg)

    yield from visit(0, 138432-201*m, 6912-10*m)


def numerator(p):
    return sum(a*b for a,b in zip(p,PRICES))


def linear_solution(matrix, rhs):
    """Exact solution when all columns are independent; reject an inconsistent RHS."""
    a = [[Fraction(c) for c in row] + [Fraction(z)] for row,z in zip(matrix,rhs)]
    d = len(a[0])-1
    for j in range(d):
        pivot = next(i for i in range(j,len(a)) if a[i][j])
        a[j],a[pivot] = a[pivot],a[j]
        v = a[j][j]
        a[j] = [x/v for x in a[j]]
        for i in range(len(a)):
            if i!=j and a[i][j]:
                v=a[i][j]
                a[i]=[x-v*y for x,y in zip(a[i],a[j])]
    assert all(row[-1]==0 for row in a[d:])
    return [a[i][-1] for i in range(d)]


def source_check(root, prices):
    import json
    from pathlib import Path
    p = Path(root)/"q8"
    instances = p/"instances"/"pricing"
    data = json.loads((p/"certificate"/"EXACT_COMBINATION.json").read_text())
    snapshot = json.loads((instances/"PROFILE_SNAPSHOT.json").read_text())["remaining"]
    assert int(data["common_denominator"]) == DEN
    assert all(numerator(row["degrees"])==v for row,v in zip(snapshot,data["alpha_numerators"],strict=True))
    sel = (0,1,3,19,120,265,354,385)
    assert linear_solution([snapshot[i]["degrees"][1:] for i in sel],
                           [data["alpha_numerators"][i] for i in sel]) == list(PRICES[1:])
    raw = json.loads((instances/"GENERATOR_HISTOGRAMS.json").read_text())
    groups = json.loads((instances/"GENERATOR_DEDUPLICATION.json").read_text())["groups"]
    found = {}
    for group,v in zip(groups,data["beta_numerators"],strict=True):
        for i in group:
            g = raw[i]
            r, t = g["root_retained"],g["counts"]
            d = r + sum(x for k,x in enumerate(t) if k & 1)
            e = r + sum(x for k,x in enumerate(t) if k & 2)
            k = r,min(d,e),max(d,e)
            found[k] = max(v,found.get(k,v))
    assert found == prices and len(snapshot)==645 and len(groups)==1751
    print("pinned source verified: 645 profile prices and 1751 root-edge prices")


def read_prices():
    import json
    from pathlib import Path
    directory=Path(__file__).parent
    pairs=json.loads((directory/"q8_parity_edge_prices.json").read_text())
    prices={tuple(map(int,k.split(","))):int(v) for k,v in pairs.items()}
    duals=json.loads((directory/"q8_parity_duals.json").read_text())
    return directory,prices,duals


def all_cuts(pp, prices, duals):
    """Return exact dual costs on both parity classes as a function of the profile."""
    unit=duals["unit"]
    ans=[]
    for r in (0,1):
        group=[]
        zero=[0]*8
        entries=[(v["a"],v["b"],zero,zero) for v in duals["plain"][r]]
        if r:entries+=duals["capacity"]
        for a,b,l,t in entries:
            assert min(l+t)>=0
            for (bit,d,e),price in prices.items():
                if bit!=r:continue
                for i,j in ((d,e),(e,d)):
                    assert unit*(a[i-1]+b[j-1]+l[i-1]*j+t[j-1]*i)>=price
            def cost(p, coeff, mult):
                return sum(p[d]*((d if r else 8-d)*coeff[d-1] +
                       (8*d-comb(d,2))*mult[d-1]) for d in range(1,9))
            group.append(([cost(p,a,l) for p in pp],[cost(p,b,t) for p in pp]))
        ans.append(group)
    return ans


def side_hull(pp, directory):
    import json
    data=json.loads((directory/"q8_parity_six_hull.json").read_text())
    verts=data["six_profiles"]
    top={(0,0,0,0,28,4,0),(0,0,0,1,26,5,0),(0,0,0,2,24,6,0)}
    for v in verts:
        L=sum(v[:3]); c=v[6]; S=sum(comb(d,3)*v[d] for d in range(7))
        e=sum(d*v[d] for d in range(7))
        assert min(v)>=0 and sum(v)==32 and c<=4 and S<=160 and e<=132
        assert not (L<=1 and S>=159 or L==0 and c==3 and S>=156 or
                    L==1 and c==4 and S>=156 or L==2 and c==4 and S==160)
        assert e<132 or tuple(v) in top
    for p,mask in zip(pp,data["basis_masks"],strict=True):
        t=[sum(p[d]*comb(d,j)*comb(8-d,6-j) for d in range(j,9) if 6-j<=8-d) for j in range(7)]
        cols=[v for i,v in enumerate(verts) if mask>>i & 1]
        w=linear_solution(list(zip(*cols)),t)
        assert min(w)>=0 and sum(w)==112
    print("one-sided six-face relaxation",len(pp),"rational decompositions using",len(verts),"local profiles")


def check(reference=None):
    directory,prices,duals=read_prices()
    if reference:source_check(reference,prices)
    pp=list(profiles(683))
    assert [len(list(profiles(m))) for m in range(684,689)] == [385,170,66,20,4]
    side_hull(pp,directory)
    values=[numerator(p) for p in pp]
    groups=all_cuts(pp,prices,duals)
    caps=len(duals["plain"][1])
    unit=duals["unit"]
    def ceiling(x):return -(-x.numerator//x.denominator)
    threshold=ceiling(2*DEN*MIN)
    local_threshold=ceiling(2048*DEN*(DELTA-M4-EPS))
    counts=Counter()
    surviving=set()
    example=(0,0,0,0,0,85,43,0,0)
    regular=False
    for i,j in combinations_with_replacement(range(len(pp)),2):
        p,q=pp[i],pp[j]
        counts["initial"]+=1
        alpha=values[i]+values[j]
        if alpha<threshold:continue
        counts["published_price"]+=1
        if p[1]>q[8] or q[1]>p[8]:continue
        counts["leaf_injection"]+=1
        def cost(pair):
            a,b=pair
            return min(a[i]+b[j],a[j]+b[i])
        missing=min(map(cost,groups[0]))
        retained=min(map(cost,groups[1][:caps]))
        if 1024*alpha+2*unit*(missing+retained)<local_threshold:continue
        counts["endpoint_transport"]+=1
        retained=min(retained,min(map(cost,groups[1][caps:])))
        if 1024*alpha+2*unit*(missing+retained)<local_threshold:continue
        counts["degree_capacity"]+=1
        surviving.update((p,q));regular|=p==q==example
    print("candidate parity profiles",len(pp))
    for key,n in counts.items():print(key,n)
    print("profiles with remaining partner",len(surviving))
    print("per-degree maxima",[max(p[d] for p in surviving) for d in range(9)])
    print("symmetric 85 degree-five, 43 degree-six pair passes",regular)
    assert regular


if __name__ == '__main__':
    import sys
    check(sys.argv[1] if len(sys.argv)>1 else None)
