"""Separate same-worker exact replay; no constructor imports."""
import itertools as it,json,math,sys
from collections import Counter,defaultdict
from pathlib import Path
P=Path(__file__).parent
def norm(a):return a[0]*a[0]+a[1]*a[1]
def distance(a,b):return norm(a)+norm(b)-2*(a[0]*b[0]+a[1]*b[1])
def image(g,z):
    c,d=g['center'];v,w=g['V'];x,y=z
    return c+v*x-w*y,d+w*x+v*y
def replay(r):
    k=r['k'];d=k//2;I=list(it.combinations(range(k),d));J=list(it.combinations(range(k),d+1));N=len(I)
    ps=r['R']+r['S']+[x[0] for x in r['buffer_certificates']];Q=math.prod(ps);Q0=math.prod(r['R']+r['S'])
    assert Q==r['Q']
    for p,t,h,s,a in r['buffer_certificates']:
        assert p==1+h*2**s and h%2==1 and h<2**s and pow(a,(p-1)//2,p)==p-1 and t*t%p==p-1
    A=[];B=[];W=[];autocorr_checks=0;profile_checks=0
    for w in r['witness']:
        ee=w.get('exponents',list(range(k)));L=w.get('L',k-1);x,y=w['gamma'];G=x*x+y*y;p=w['private_prime'];assert p>2*k and G==w['orbit_norm'] and G%p==0
        assert all(p%t for t in range(2,math.isqrt(p)+1)) and x%Q0==1 and y%Q0==0
        t=next(t for t in range(1,p) if t*t%p==p-1);assert {(x+t*y)%p,(x-t*y)%p}=={0,1}
        def power(a,b,n):
            return tuple(sum(math.comb(n,j)*a**(n-j)*b**j*(-1)**(j//2) for j in range(e,n+1,2)) for e in (0,1))
        z=[]
        for j in ee:
            a,b=power(x,y,j);c,e=power(x,-y,L-j);z.append((-a*c+b*e,-a*e-b*c))
        assert z==[tuple(v) for v in w['z']] and all(norm(v)==w['label'] for v in z)
        assert len({tuple(sum(z[i][e] for i in T) for e in (0,1)) for t in range(k+1) for T in it.combinations(range(k),t)})==2**k
        def point(T):return tuple(sum(z[i][e] for i in T)+(d+1 if e==0 else 0) for e in (0,1))
        aa=list(map(point,I));bb=list(map(point,J));corr_to_label={};label_to_corr={};fibers=defaultdict(set)
        traces=[2*power(x,y,2*h)[0] for h in range(1,L+1)]
        assert all(t%p==1 for t in traces)
        for i,u in enumerate(I):
            for j,v in enumerate(J):
                c=tuple(int(t in u)-int(t in v) for t in range(k));s=distance(aa[i],bb[j]);profile_checks+=1
                cc=[0]*(L+1)
                for e,a in zip(ee,c):cc[e]=a
                corr=tuple(sum(cc[t]*cc[t+h] for t in range(L+1-h)) for h in range(L+1));formula=G**L*corr[0]+sum(G**(L-h)*traces[h-1]*corr[h] for h in range(1,L+1));assert s==formula;autocorr_checks+=1
                assert corr_to_label.setdefault(corr,s)==s and label_to_corr.setdefault(s,corr)==corr
                fibers[s].add(c)
        assert len(fibers)==w['local']
        if 'profiles' in w:assert sum(map(len,fibers.values()))==w['profiles'] and max(map(len,fibers.values()))==w['max_profile_fiber']
        W.append((aa,bb,w['label']))
    for g in r['groups']:
        aa,bb,_=W[g['type']];A.extend(image(g,z) for z in aa);B.extend(image(g,z) for z in bb)
    n=len(A);assert n==r['n']==len(B)==len(set(A))==len(set(B)) and not set(A)&set(B)
    radius2=max(map(norm,A+B));assert radius2==r['radius2']<Q**4
    local_labels=set();mixed_labels=set();counts=Counter();cols=[Counter() for _ in B];minpin=n;support_checks=0;val_checks=0;inc=0
    for ai,a in enumerate(A):
        h=r['groups'][ai//N];row=Counter();target=norm(h['V'])*W[h['type']][2]
        for bi,b in enumerate(B):
            g=r['groups'][bi//N];q=r['witness'][g['type']]['q'];s=distance(a,b);assert s>0
            row[s]+=1;cols[bi][s]+=1
            (local_labels if ai//N==bi//N else mixed_labels).add(s)
            for t,p in enumerate(ps):
                assert (s%p==0)==(q%p==0 or h['h'][t]==g['h'][t]);support_checks+=1
                if h['h'][t]==g['h'][t]:assert (s%(p*p)==0)==(q%p!=0);val_checks+=1
            if ai//N==bi//N and set(I[ai%N])<=set(J[bi%N]):assert s==target;inc+=1
        counts.update(row);minpin=min(minpin,len(row))
    assert len(counts)==r['palette'] and math.gcd(*counts)==r['gcd']==1 and minpin==r['forward_min'] and min(map(len,cols))==r['reverse_min'] and max(counts.values())==r['global_max_fiber'] and inc==n*(d+1)
    return dict(n=n,k=k,actual_palette=len(counts),mixed_pairs=n*n,local_formula_checks=autocorr_checks,local_profile_checks=profile_checks,support_checks=support_checks,matching_valuation_checks=val_checks,incidence_edges=inc,minimum_forward_pin=minpin,minimum_reverse_pin=min(map(len,cols)),gcd=1,strictly_subperiod=True,local_labels=len(local_labels),off_group_labels=len(mixed_labels),local_off_intersection=len(local_labels & mixed_labels))
out=[]
source=sys.argv[1] if len(sys.argv)>1 else 'rotation-results.json'
data=json.loads((P/source).read_text())
if len(sys.argv)>2:data=[data[int(sys.argv[2])]]
for r in data:
    o=replay(r);out.append(o);print(o,flush=True)
(P/(source.removesuffix('.json')+'-replay.json')).write_text(json.dumps(out,indent=2)+'\n')
