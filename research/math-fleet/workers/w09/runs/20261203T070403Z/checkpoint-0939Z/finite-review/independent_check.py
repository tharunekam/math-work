"""Verify receipt consistency, sample raw polynomial layers, and sample anchor cuts."""
import hashlib
import json
import re
from collections import Counter, defaultdict
from itertools import accumulate, product
from math import comb, factorial, prod
from pathlib import Path

base = Path(__file__).resolve().parents[1]
receipt = base/'contraction/finite-exact-receipt.jsonl'
lines = [json.loads(line) for line in receipt.read_text().splitlines()]
assert [r['n'] for r in lines[1:]] == list(range(7,17))
for name, expected in lines[0]['source_sha256'].items():
    folder = 'structural' if name in ('transport.py','minshift.py') else 'contraction'
    assert hashlib.sha256((base/folder/name).read_bytes()).hexdigest() == expected
records = {}
totals = Counter()
for row in lines[1:]:
    n=row['n']; m=n-1; r=2*m; D=n*r
    kinds = Counter()
    assert row['degrees'] == D+1 == len(row['by_degree'])
    for d in range(D+1):
        rec=row['by_degree'][str(d)]
        records[n,d]=rec
        kinds[rec['kind']]+=1
        if rec['kind']=='nonnegative_orbit_coefficients':
            assert d in (D,D-1) and rec['shapes']==1
        else:
            assert rec['kind'] in ('common_anchor','translated_muirhead')
            assert rec['demand']==rec['delivered'] and isinstance(rec['demand'],int)
            assert rec['demand']>0 and rec['nodes']>2 and rec['edges']>0
            assert re.fullmatch('[0-9a-f]{64}',rec['flow_sha256'])
        if rec['kind']=='common_anchor':
            # Source-side scalar demand directly from the original RHS marginal law.
            W=sum(comb(m,j)*comb(D-2*j-r*t,D-d)
                  for j in range(m+1) for t in (0,1) if 2*j+r*t<=d)
            assert rec['demand']==n**r*W
    assert kinds['common_anchor']==row['anchor'] and sum(kinds.values())-row['anchor']==row['residual']
    totals.update(kinds)


def compositions(v, length):
    if length==1:
        yield (v,)
        return
    for k in range(v+1):
        for tail in compositions(v-k,length-1):
            yield (k,)+tail


def anchor_cut_checks():
    n=7; m=6; r=12; D=84
    orbit=Counter()
    for k in compositions(r,n):
        orbit[k[0], tuple(sorted(k[1:],reverse=True))]+=factorial(r)//prod(map(factorial,k))
    assert sum(orbit.values())==n**r
    rhs=[]
    for h,t in product(range(n),(0,1)):
        a=2*h+r*t
        beta=tuple(2*h-2*t+(2*n if i<m-h else 0) for i in range(m))
        rhs.append((a,beta,comb(m,h)*n**r))
    signatures=Counter()
    for (k0,occ),count in orbit.items():
        b=n*k0
        lam=tuple(n*k for k in occ)
        mask=0
        for c,(a,beta,_) in enumerate(rhs):
            target=D-max(a,b)
            # Largest possible target top-prefix sums under any deletion.
            tops=[min(v,target) for v in accumulate(beta)]
            # Smallest possible donor call at k is (target - sum min(lam_i,k))_+.
            # Compare it to the maximum target call across all deletion outcomes.
            ok=True
            for k in range(max(lam[0],beta[0])+1):
                least=max(0,target-sum(min(v,k) for v in lam))
                if any(least<prefix-h*k for h,prefix in enumerate(tops,1)):
                    ok=False
                    break
            if ok: mask |= 1<<c
        signatures[b,mask]+=count*2**n
    full=(1<<len(rhs))-1
    result={}
    for d in (12,66,67):
        s=D-d
        supplies=[0]*(full+1)
        for (b,mask),count in signatures.items():
            if b<=d: supplies[mask]+=count*comb(D-b,s)
        capacity=sum(supplies)
        for i in range(len(rhs)):
            bit=1<<i
            for mask in range(full+1):
                if mask&bit: supplies[mask]+=supplies[mask^bit]
        demand=[v*comb(D-a,s) if a<=d else 0 for a,_,v in rhs]
        t=[0]*(full+1)
        min_slack=capacity
        for J in range(1,full+1):
            bit=J&-J
            t[J]=t[J^bit]+demand[bit.bit_length()-1]
            min_slack=min(min_slack,capacity-supplies[full^J]-t[J])
        assert (min_slack>=0)==(records[n,d]['kind']=='common_anchor')
        result[d]=str(min_slack)
    return result


def direct_coefficient(n,p):
    # All omitted upper variables and the minimum input equal 1 at z=1.
    # Keep only powers <= p in each of the q nonzero increment coordinates.
    q=len(p); r=2*(n-1); zero=(0,)*q
    unit={zero:1}
    def add(a,b):
        out=dict(a)
        for k,v in b.items():out[k]=out.get(k,0)+v
        return out
    def mul(a,b):
        out=defaultdict(int)
        for x,v in a.items():
            for y,w in b.items():
                z=tuple(i+j for i,j in zip(x,y))
                if all(i<=j for i,j in zip(z,p)): out[z]+=v*w
        return dict(out)
    def xi(i,k):
        if i>=q:return unit
        return {tuple(j if h==i else 0 for h in range(q)):comb(k,j)
                for j in range(min(k,p[i])+1)}
    total={}
    for i in range(n):total=add(total,xi(i,n))
    L=R=unit
    for _ in range(r):L=mul(L,total)
    for i in range(n):
        omitted=unit
        for j in range(q):
            if i!=j:omitted=mul(omitted,xi(j,2))
        R=mul(R,add(xi(i,r),omitted))
    return (2**n)*L.get(p,0) -(n**r)*R.get(p,0)


def parts(t,maxpart):
    if t==0:
        yield ()
    for k in range(1,min(maxpart,t)+1):
        for tail in parts(t-k,k):yield (k,)+tail


def residual_checks():
    tests=[]
    for n,degrees in [(7,range(6)),(16,range(4))]:
        m=n-1; D=2*n*m
        for s in degrees:
            weights={}
            for p in parts(s,s):
                if len(p)>m:continue
                padded=p+(0,)*(m-len(p))
                orbit=factorial(m)//prod(map(factorial,Counter(padded).values()))
                weights[padded]=direct_coefficient(n,p)*orbit
            debts=[(p,-w) for p,w in weights.items() if w<0]
            supplies=[(p,w) for p,w in weights.items() if w>0]
            rec=records[n,D-s]
            assert sum(w for _,w in debts)==rec.get('demand',0)
            # For each subset of negative orbits, check the weighted Hall inequality
            # directly under full majorization, with no flow solver.
            def edge(a,b):
                return all(x>=y for x,y in zip(accumulate(a),accumulate(b)))
            for mask in range(1,1<<len(debts)):
                chosen=[item for j,item in enumerate(debts) if mask>>j&1]
                available=sum(w for a,w in supplies if any(edge(a,b) for b,_ in chosen))
                assert available>=sum(w for _,w in chosen)
            tests.append((n,s,len(weights)))
    return tests


if __name__=='__main__':
    print('receipt_sha256',hashlib.sha256(receipt.read_bytes()).hexdigest())
    print('all_records',dict(totals),'sum',sum(totals.values()))
    print('n7_anchor_Hall_slack',anchor_cut_checks())
    print('direct_expansion_and_residual_Hall',residual_checks())
