#!/usr/bin/env python3
"""Independent finite-field doubling tables for the matching-field second covers."""
import ast
import hashlib
import json
from collections import defaultdict
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'general/ratio2/matching-descent'
OUT=ROOT/'root/matching-good-review'
OUT.mkdir(parents=True,exist_ok=True)

def span(basis):
    values={0}
    for b in basis:values|={a^b for a in values}
    return values

def val(coeffs,x,p):
    return sum(c*pow(x,i,p) for i,c in enumerate(coeffs))%p

def character(a,p):
    a%=p
    assert a
    v=pow(a,(p-1)//2,p)
    assert v in (1,p-1)
    return int(v==p-1)

def complete_table(p,k,g,q,coeffs,roots):
    # Enumerate every group point and the entire quartic projective model.
    # Quadratic characters use Euler's criterion, independently of root-table membership.
    squares={}
    for w in range(p):squares.setdefault(w*w%p,[]).append(w)
    a2,a4,a6=coeffs
    cubic=[a6,a4,a2,1]
    pts={None}
    for x in range(p):pts.update((x,w) for w in squares.get(val(cubic,x,p),()))
    assert len(pts)==1+p+sum(0 if not val(cubic,x,p) else (1 if character(val(cubic,x,p),p)==0 else -1) for x in range(p))
    rlist=[r for r,_ in roots]
    assert sorted(rlist)==[x for x in range(p) if val(cubic,x,p)==0]
    inv=lambda x:pow(x%p,-1,p)
    t0=(-18 if k==1 else 18)%p
    a,b,c,d,e=g[4],g[3],g[2],g[1],g[0]
    assert e%p==q*q%p and q%p
    quartic_image={}
    for t in range(p+1):
        if t==p:
            images=[(2*q*w%p,(q*b+d*w)%p) for w in squares.get(a%p,())]
        else:
            z=(9*t-t0)%p;images=[]
            for w in squares.get(val(g,z,p),()):
                if z==0 and w==q%p:P=None
                elif z==0:
                    X=(d*d*inv(4*q*q)-c)%p
                    P=(X,(-d*X-2*q*q*b)*inv(2*q)%p)
                else:
                    X=(2*q*(w+q)+d*z)*inv(z*z)%p
                    P=(X,((X*X-4*q*q*a)*z-d*X-2*q*q*b)*inv(2*q)%p)
                images.append(P)
        for P in images:
            assert P in pts and P not in quartic_image
            quartic_image[P]=t
    assert set(quartic_image)==pts,'projective quartic map failed to cover group'
    allowed=defaultdict(set)
    for P in pts:
        if P is None:double=None;mask=0
        else:
            x,y=P
            if y==0:double=None
            else:
                slope=(3*x*x+2*a2*x+a4)*inv(2*y)%p
                X=(slope*slope-a2-2*x)%p
                double=(X,(slope*(x-X)-y)%p)
            mask=0
            for j,r in enumerate(rlist):
                v=(x-r)%p if x!=r else (3*r*r+2*a2*r+a4)%p
                mask|=character(v,p)<<j
        assert double in pts
        allowed[mask].add(quartic_image[double])
    return [m for _,m in roots],dict(allowed),len(pts)

directions={};embeddings=defaultdict(list);higher=defaultdict(list)
for line in (BASE/'good.txt').read_text().splitlines():
    if line.startswith('DIRECTIONS '):
        p,k,ds=ast.literal_eval(line[11:]);directions[p,k]=set(ds)
    if line.startswith('GOOD '):
        p,k,j,g,q,co,rs=ast.literal_eval(line[5:]);embeddings[p,k].append((j,g,q,co,rs))
for line in (BASE/'high.txt').read_text().splitlines():
    if line.startswith('HIGH '):
        p,k,j,f,row,z0,z1=ast.literal_eval(line[5:]);higher[p,k].append(([row],{0:set(z0),1:set(z1)}))
candidate=[span(x['basis']) for x in json.loads((BASE/'combined.json').read_text())]
live={k+1:set(v) for k,v in enumerate(candidate)}
controls={1:[(-1,2,9625876),(-16,5,10018860)],
          2:[(1,2,9003468),(-4,1,15016040),(8,7,13975888),(-10,13,6701212)]}
control_checks=0;steps=[];groups=[]
for p,k in sorted(directions):
    ds={t for t in directions[p,k] if t==p or any(((pow(t,5,p)-2)*pow(x,4,p)-5*(pow(t,3,p)-2)*x*x+4*(t-2))%p==0 for x in range(p))}
    tables=[]
    for j,g,q,co,rs in embeddings[p,k]:
        rows,allow,n=complete_table(p,k,g,q,co,rs)
        tables.append((rows,allow));groups.append([p,k,j,n])
    tables+=higher[p,k]
    for num,den,mask in controls[k]:
        t=num*pow(den,-1,p)%p if den%p else p
        if t not in ds:continue
        for rows,allowed in tables:
            code=sum(((mask&r).bit_count()%2)<<j for j,r in enumerate(rows))
            assert t in allowed.get(code,set()),('known point rejected',p,k,num,den)
            control_checks+=1
    before=set(live[k])
    for mask in before:
        allowed_t=set(ds)
        for rows,allowed in tables:
            code=sum(((mask&r).bit_count()%2)<<j for j,r in enumerate(rows))
            allowed_t.intersection_update(allowed.get(code,set()))
        if k==2 and mask==13975888:
            t=8*pow(7,-1,p)%p if p!=7 else p
            assert t in allowed_t,'true overlapping LCM control rejected'
        if not allowed_t:live[k].remove(mask)
    steps.append([p,k,len(ds),len(tables),sorted(before-live[k]),len(live[k])])
expected=json.loads((BASE/'good_sieve.json').read_text())
assert steps==expected['steps']
assert {str(k):sorted(v) for k,v in live.items()}==expected['surviving']
assert list(map(len,live.values()))==[8,48]
inputs=['combined.json','good.txt','high.txt','good_sieve.json']
rec=dict(source_sha256={n:hashlib.sha256((BASE/n).read_bytes()).hexdigest() for n in inputs},
         independently_enumerated_degree_one_groups=groups,known_control_checks=control_checks,
         surviving={k:sorted(v) for k,v in live.items()},
         comparison='All stage exclusions agree with corrected producer; every projective quartic fiber and finite elliptic point enumerated independently',
         scope='Necessary finite restrictions on the matching second covers only; coefficient-two and the original problem remain open')
(OUT/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,finite_groups=len(groups),known_control_checks=control_checks,surviving_counts=[len(v) for v in live.values()],receipt=str(OUT/'receipt.json'))))
