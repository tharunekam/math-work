"""Prove that a near-optimal affine exponential graph must use the packet's prime."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from random import Random


CASES = {
    "H10": (1039,991,3,843251,440450,"832fd9e44b15898788c8d04000a713ca61f97bc3fc66fbeef98c45757fb25aed"),
    "H15": (33287,32527,5,814585861,561517773,"2820827e4b091f880ec9cfbd64791cc1f53ac7c591780bd41df99107536a47c8"),
}


def read_input(path, case):
    raw=Path(path).read_bytes()
    assert sha256(raw).hexdigest()==CASES[case][-1]
    xs=json.loads(raw)["marks"]
    assert sorted(set(xs))==xs
    return xs


def relation(values):
    a,b,c,d,e,f=values
    assert len(set(values))==6 and a+b+c==d+e+f
    return a*b+a*c+b*c-d*e-d*f-e*f, a*b*c-d*e*f


def determinant(x,y):
    return x[0]*y[1]-y[0]*x[1]


def common_divisor(rows):
    return gcd(*(determinant(i,j) for i,j in combinations(rows,2)))


def clean_divisor(value,prime,score):
    if value==0 or value%prime:
        return False
    while value%prime==0:
        value//=prime
    for d in range(2,min(score,isqrt(value))+1):
        while value%d==0:
            value//=d
    return value<=score


def verify(xs, groups, case, needed=None):
    prime,score,*_=CASES[case]
    if needed is None:
        needed=len(xs)-score+1
    used=set()
    quotients=[]
    for group in groups:
        assert len(group)==3
        ids=[i for row in group for i in row]
        assert len(ids)==18 and len(set(ids))==18 and not used.intersection(ids)
        assert all(0<=i<len(xs) for i in ids)
        used.update(ids)
        linear=[relation([xs[i] for i in row]) for row in group]
        divisor=common_divisor(linear)
        assert clean_divisor(divisor,prime,score)
        quotients.append(divisor//prime)
    assert len(groups)>=needed
    return {"disjoint_groups":len(groups),"distinct_input_marks":len(used),
            "min_gcd_over_prime":min(quotients),"max_gcd_over_prime":max(quotients)}


def find_relation(xs, pool, rng):
    # Place triples in a single residue class so equal integer sums are easy to find.
    modulus=max(8,1<<(len(pool).bit_length()-3))
    residue=defaultdict(list)
    for i in pool:
        residue[xs[i]%modulus].append(i)
    seen={}
    for _ in range(1000000):
        a,b=rng.choice(pool),rng.choice(pool)
        if a==b:
            continue
        available=residue.get((-xs[a]-xs[b])%modulus)
        if not available:
            continue
        c=rng.choice(available)
        if c==a or c==b:
            continue
        triple=tuple(sorted((a,b,c)))
        total=xs[a]+xs[b]+xs[c]
        other=seen.setdefault(total,triple)
        if triple!=other and set(triple).isdisjoint(other):
            return list(other+triple)
    raise RuntimeError("no collision in this search batch")


def generate(xs,case):
    prime,score,g,v,t,_=CASES[case]
    pool={j for j,x in enumerate(xs) if v*(x+t)%prime==pow(g,v*(x+t),prime)}
    rng=Random(prime)
    groups=[]
    while len(groups)<len(xs)-score+1:
        group=[]
        temporary=set()
        for _ in range(3):
            row=find_relation(xs,sorted(pool-temporary),rng)
            temporary.update(row)
            group.append(row)
        linear=[relation([xs[i] for i in row]) for row in group]
        if clean_divisor(common_divisor(linear),prime,score):
            pool.difference_update(temporary)
            groups.append(group)
    return groups



def remove_prime_support(n,factors):
    while (common:=gcd(n,factors))>1:
        n//=common
    return n



def field_controls(xs,groups,case):
    """Check the prime-subfield descent conditions on the original integer marks."""
    p,score,*_=CASES[case]
    rotation=CASES[case][4]
    support=set()
    group_gcds=[]
    residue_counts={}
    for group in groups:
        values=[xs[i] for row in group for i in row]
        group_gcds.append(gcd(*(x-values[0] for x in values[1:])))
        for row in group:
            terms=[xs[i] for i in row]
            a,b=relation(terms)
            assert a%p!=0 and (a*rotation+b)%p==0
            dg=gcd(*(x-terms[0] for x in terms[1:]))
            assert dg>0
            for q in range(2,dg+1):
                if dg%q==0 and all(q%k for k in range(2,isqrt(q)+1)):
                    support.add(q)
    assert set(group_gcds)=={1} and support=={2,3}
    for q in sorted(support):
        residue_counts[q]=max(sum(x%q==a for x in xs) for a in range(q))
    cap={"H10":924,"H15":32043}[case]
    assert max(residue_counts.values())<=cap and 2*(cap+1)>p-1 and score>cap
    return {"row_difference_prime_factors":sorted(support),
            "largest_single_residue_classes":residue_counts,"all_group_differences_coprime":True}


def raw_controls(xs,groups,case):
    """Check the small characteristics which survive without the distinct-label capacity bound."""
    p,score,*_=CASES[case]
    small=set()
    raw_rows=[]
    for group in groups:
        rows=[relation([xs[i] for i in row]) for row in group]
        raw_rows.extend(rows)
        cofactor=common_divisor(rows)//p
        for q in range(2,isqrt(cofactor)+1):
            if cofactor%q==0:
                small.add(q)
            while cofactor%q==0:
                cofactor//=q
        if cofactor>1:
            small.add(cofactor)
    checks={}
    for q in sorted(small):
        nonzero=sum(a%q!=0 for a,b in raw_rows)
        assert nonzero>len(xs)-score
        positions=Counter((x%q,x%(q-1)) for x in xs)
        best=0
        for g in range(1,q):
            powers=[pow(g,j,q) for j in range(q-1)]
            for a in range(1,q):
                hist=[0]*q
                for (x,j),copies in positions.items():
                    hist[(powers[j]-a*x)%q]+=copies
                best=max(best,max(hist))
        assert best<score
        checks[q]={"nonzero_slopes":nonzero,"largest_raw_fit":best}
    assert (p-1)//2+len(xs)-score<score
    return checks

def robust_bound(xs,groups,case):
    """Upper bound on the score of any graph over a different prime, using the same rows."""
    p,score,*_=CASES[case]
    rows=[relation([xs[i] for i in row]) for group in groups for row in group]
    cutoff=len(xs)-len(rows)
    small=prod(n for n in range(2,cutoff+1) if all(n%i for i in range(2,isqrt(n)+1)))
    reduced=[]
    for a,b in rows:
        scale=gcd(a,b)
        assert scale>0 and remove_prime_support(scale,small*p)==1
        reduced.append((a//scale,b//scale))
    # A successful test of level cap rules out cap later simultaneous rows,
    # so the earliest row plus all others has cardinality at most cap.
    cap={"H10":4,"H15":3}[case]
    comparisons=0
    for i,row in enumerate(reduced):
        seen=1
        levels=[1]*(cap+1)
        for other in reduced[i+1:]:
            v=abs(determinant(row,other))
            assert v
            while v%p==0:
                v//=p
            for k in range(cap,2,-1):
                levels[k]=lcm(levels[k],gcd(levels[k-1],v))
            levels[2]=lcm(levels[2],gcd(seen,v))
            seen*=v
            comparisons+=1
        assert remove_prime_support(levels[cap],small)==1
    upper=len(xs)-len(rows)+cap
    fixed_runner={"H10":333,"H15":2973}[case]
    return {"pair_determinants":comparisons,"different_prime_upper":upper,
            "guaranteed_unique_after_replacements":(score-max(upper,fixed_runner)-1)//2}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("H10")
    cli.add_argument("H15")
    cli.add_argument("certificate")
    cli.add_argument("--generate",action="store_true")
    cli.add_argument("--robust",action="store_true",help="also certify global replacement tolerance")
    ns=cli.parse_args()
    packets={name:read_input(getattr(ns,name),name) for name in CASES}
    path=Path(ns.certificate)
    if ns.generate:
        groups={name:generate(xs,name) for name,xs in packets.items()}
        # One group per line, preserving readable index rows.
        document="{\n"+",\n".join('  "'+name+'": [\n'+
            ",\n".join("    "+json.dumps(group,separators=(",",":")) for group in groups[name])+"\n  ]"
            for name in CASES)+"\n}\n"
        path.write_text(document)
    groups=json.loads(path.read_text())
    for name,xs in packets.items():
        receipt=verify(xs,groups[name],name)
        receipt.update(field_controls(xs,groups[name],name))
        receipt["small_characteristics_raw_fits"]=raw_controls(xs,groups[name],name)
        if ns.robust:
            receipt.update(robust_bound(xs,groups[name],name))
        print(name,json.dumps(receipt,sort_keys=True))
