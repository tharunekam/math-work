"""Independent reduction rank lower bounds and exact first 2-division coset representatives."""
from fractions import Fraction as F
from math import isqrt
from pell_ec import Curve,point
from odd_saturation import basisstep,add,mul
from saturate import all_halves
import json,sys
from itertools import combinations

def rank_certs(a,b,c,P,primes,ell=3):
    D=a*b*c; A=a*b+a*c+b*c;B=D*(a+b+c)
    e=[-a*b,-a*c,-b*c]
    disc=2*(e[0]-e[1])*(e[1]-e[2])*(e[2]-e[0])
    rows=[];cert=[];no_tors=None
    for p in primes:
        if p==ell or disc%p==0:continue
        qr={z*z%p for z in range(p)}
        N=1+sum(1 if (z:=(x-e[0])*(x-e[1])*(x-e[2])%p)==0 else (2 if z in qr else 0) for x in range(p))
        if N%ell:
            if not no_tors:no_tors=[p,N]
            continue
        if N%(ell*ell)==0:continue
        pts=[mul(N//ell,(int(x)%p,int(y)%p),A,B,p) for x,y in P]
        q=next((u for u in pts if u is not None),None)
        if q is None:continue
        logs={None:0};v=None
        for k in range(1,ell):v=add(v,q,A,B,p);logs[v]=k
        row=[logs[v] for v in pts]
        if basisstep(row,rows,ell):cert.append([p,N,row])
        if len(rows)==len(P) and no_tors:break
    return {'l':ell,'rank_lower_bound':len(rows)-(0 if no_tors else 1),'independent_seed_indices':[i for i,_ in rows],
            'torsion_excluding_prime_and_order':no_tors,'rows':cert}

def height(P):
    if P is None:return 0,0,0
    x=P[0];return max(abs(x.numerator).bit_length(),x.denominator.bit_length()),abs(x.numerator)+x.denominator,abs(x.numerator)

def reduce_height(P,bases,tors,C):
    directions=bases+[C.neg(p) for p in bases]
    for _ in range(20):
        best=P
        for h in [P]+[C.add(P,d) for d in directions]:
            for T in tors:
                q=C.add(h,T)
                if height(q)<height(best):best=q
        if best==P:break
        P=best
    return P

def inspect(triple,xs,primes):
    a,b,c=triple;C=Curve(a,b,c);e=[F(-a*b),F(-a*c),F(-b*c)]
    bases=[point(x,a,b,c) for x in [0,*xs]]
    tors=[None,*[(v,F(0)) for v in e]]
    old={None}
    frontier={None}
    dirs=bases+[C.neg(p) for p in bases]
    for _ in range(3):
        frontier={C.add(q,d) for q in frontier for d in dirs}-old
        old.update(frontier)
    oldx={x[0] if x else None for q in old for T in tors if (x:=C.add(q,T)) is not None}
    byx={}
    allgen=bases+tors[1:3]
    for mask in range(1,2**len(allgen)):
        q=None
        for i,h in enumerate(allgen):
            if mask&(1<<i):q=C.add(q,h)
        if q is None:continue
        halves=all_halves(q,e,C)
        if not halves:continue
        H=reduce_height(halves[0],bases,tors,C)
        if H is None or H[0] in oldx:continue
        if H[0] not in byx:byx[H[0]]={'parity_mask':mask,'curve_x':str(H[0]),'curve_y':str(abs(H[1])),
                                      'original_x':str(H[0]/C.d)}
    rank=rank_certs(a,b,c,bases,primes,3)
    return {'coefficients':triple,'known_positive_inputs':xs,'rank':rank,'new_coset_representatives':list(byx.values())}

if __name__=='__main__':
    p=[i for i in range(3,450) if all(i%j for j in range(2,isqrt(i)+1))]
    rows=[]
    for line in open(sys.argv[1]):
        a,b,c,k,*xs=map(int,line.split());assert len(xs)==k
        row=inspect([a,b,c],xs,p);rows.append(row)
    open(sys.argv[2],'w').write(json.dumps(rows,indent=2)+'\n')
    from collections import Counter
    print('rank only proven lower bounds:',Counter(i['rank']['rank_lower_bound'] for i in rows),
          'extra cosets',sum(len(i['new_coset_representatives']) for i in rows))
    with open(sys.argv[3],'w') as f:
        for r in sorted(rows,key=lambda x:-x['rank']['rank_lower_bound']):
            a,b,c=r['coefficients'];xs=r['known_positive_inputs']
            cs=r['new_coset_representatives']
            print(a,b,c,len(xs),*xs,len(cs),*(s for p in cs for s in [p['curve_x'],p['curve_y']]),file=f)
