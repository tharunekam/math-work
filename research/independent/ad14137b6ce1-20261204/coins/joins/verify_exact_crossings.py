"""Independent finite checks of the exact balanced dual threshold and crossings."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def integer_frontiers(limit):
    F=[((0,0),),((1,0),)]
    for v in range(2,limit+1):
        if v%2==0:
            F.append(F[v//2]); continue
        possible={(p+1,n) for p,n in F[v//2]}
        possible.update((p,n+1) for p,n in F[v//2+1])
        row=[]
        for p,n in sorted(possible):
            if not row or n<row[-1][1]:
                row.append((p,n))
        F.append(tuple(row))
    return F


def check_carries(l):
    count=0
    for y in range(1,1<<l):
        b=[(y>>i)&1 for i in range(l)]
        for cvec in range(1<<l):
            c=[0]+[(cvec>>i)&1 for i in range(l)]
            delta=[x+c[i]-2*c[i+1] for i,x in enumerate(b)]
            if any(abs(x)>1 for x in delta):continue
            pos=sum(x>0 for x in delta)+c[l]
            neg=sum(x<0 for x in delta)
            assert pos==sum(b)-sum(z*ci for z,ci in zip(b,c))
            assert neg==sum((1-z)*ci for z,ci in zip(b,c))+c[l]
            assert sum(x*(1<<i) for i,x in enumerate(delta))+(c[l]<<l)==y
            count+=1
    return count


def audit_edges(frontiers):
    points=0;edges=0
    for f in frontiers[1:]:
        hull=[]
        for pp,nn in f:
            while len(hull)>=2:
                x,y=hull[-2];u,v=hull[-1]
                if (u-x)*(nn-v)>(v-y)*(pp-u):break
                hull.pop()
            hull.append((pp,nn))
        for (p0,n0),(p1,n1) in zip(hull,hull[1:]):
            dx=p1-p0
            for p in range(p0,p1+1):
                qnum=(p1-p)*n0+(p-p0)*n1
                if qnum%dx==0:
                    assert (p,qnum//dx) in f
                    points+=1
            edges+=1
    return edges,points


def check_crossing(frontiers):
    import math
    outputs=Counter()
    for y,f in enumerate(frontiers[1:],1):
        m=min(max(p,n) for p,n in f)-1
        if m<2:continue
        # Since ordinary price at theta=0 is zero, f(theta)>m first holds
        # to the right of the greatest root of an increasing payment line.
        candidates=[Fraction(m-n,p-n) for p,n in f if p>n]
        th=max(candidates)
        costs=[(th*p+(1-th)*n,p-n) for p,n in f]
        assert min(costs)[0]==m and min(costs)[1]>0 and 0<th<1
        assert th.denominator<=y.bit_length()+1
        outputs[m,th]+=1
    return sum(outputs.values()),len(outputs)


def main():
    limit=1<<16
    f=integer_frontiers(limit)
    e,p=audit_edges(f)
    w,c=check_crossing(f)
    carry=check_carries(8)
    references={}
    for m in range(2,15):
        file=HERE/(f'exact-bad-budget-{m}.json' if m<6 else f'packed-bad-budget-{m}.json')
        for row in json.loads(file.read_text())['rows']:
            references[m,row['width']]=int(row['bad'])
    for prefix in ['pruned-b','hard-joint-b']:
        for f in HERE.glob(prefix+'*-w*.json'):
            row=json.loads(f.read_text())
            if row['status']=='complete':references[row['budget'],row['width']]=int(row['bad_lower'])
    checks=[]
    source_hash=sha256((HERE/'exact_crossing.cpp').read_bytes()).hexdigest()
    for f in sorted(HERE.glob('exact-crossings-budget*.json')):
        data=json.loads(f.read_text()); assert data['source_sha256']==source_hash
        n=0
        for row in data['rows']:
            key=(row['budget'],row['width'])
            if key in references:
                assert references[key]==int(row['bad']), (key,references[key],row['bad'])
                n+=1
        checks.append(dict(file=f.name,rows=len(data['rows']),external_rows_matched=n,
                           receipt_sha256=sha256(f.read_bytes()).hexdigest()))
    result=dict(scope='finite arithmetic and finite representation checks',
                unpruned_values_checked=limit,exposed_edges=e,lattice_points_on_edges=p,
                carry_paths_checked=carry,direct_upward_crossings=w,price_budget_cells=c,
                source_sha256=source_hash,count_receipts=checks)
    (HERE/'exact-balanced-dual-audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()
