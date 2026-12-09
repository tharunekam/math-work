"""Certified physical interval population at each algebraic full-palette marker coordinate."""
import json,math,runpy,sys
from pathlib import Path
from itertools import combinations
from functools import cache
from flint import arb,acb,ctx,fmpq,fmpz_poly
P=Path(__file__).resolve().parent;W=runpy.run_path(str(P/'words.py'))
def sq(z):
    return z.real*z.real+z.imag*z.imag
def compatible(a,b):
    return (a-b).contains(0)
@cache
def pins(m,k,bits):
    frame=W['Frame'](m);vals=[acb(0)];source=W['MODELS'][m]
    for _,j in source['pins']:
        v=arb(fmpq(2*k*j,source['torsion']))
        vals.append(acb(v.cos_pi(),v.sin_pi()))
    labels=[];pairs=[]
    for i,j in combinations(range(5),2):
        d=frame.distance(frame.pins[i],frame.pins[j])
        if d not in labels:labels.append(d);pairs.append((i,j))
    return vals,[sq(vals[i]-vals[j]) for i,j in pairs],pairs
def bound(m,k,bits,x,words):
    pin,h,_=pins(m,k,bits);H=h+[sq(x-z) for z in pin]
    if any(t.is_zero() for t in H) or any((a-b).is_zero() for a,b in combinations(H,2)):
        return {'inadmissible':True,'upper':0}
    a,b=pin[1:3];D=2*(a.real*b.imag-a.imag*b.real);assert not D.contains(0)
    enough=11;sites=[];IDs=[]
    for i,(t,j,l) in words:
        U=H[t]-H[j]+1;V=H[t]-H[l]+1
        z=acb((b.imag*U-a.imag*V)/D,(a.real*V-b.real*U)/D)
        if not compatible(sq(z),H[t]):continue
        if any(not any(compatible(sq(z-w),c) for c in H) for w in [pin[3],pin[4],x]):continue
        IDs.append(i);sites.append(z)
    if len(sites)<enough:return {'upper':6+len(sites)}
    links=[{j for j,b in enumerate(sites) if j!=i and any(compatible(sq(a-b),c) for c in H)} for i,a in enumerate(sites)]
    best=[]
    def walk(picked,tail):
        nonlocal best
        if len(picked)>len(best):best=picked
        if len(best)>=enough:return
        for j,i in enumerate(tail):
            if len(picked)+len(tail)-j<=len(best) or len(best)>=enough:return
            walk(picked+[i],[v for v in tail[j+1:] if v in links[i]])
    walk([],list(range(len(sites))))
    return {'upper':6+len(best),**({'possible':IDs,'witness':[IDs[i] for i in best]} if len(best)>=enough else {})}
def rows(m):
    d=[]
    for f in sorted(P.glob(f'word-projections-{m}-*.json')):
        z=json.loads(f.read_text());assert len(d)==z['start'];d.extend(z['rows'])
    return d
def grade(m,h,wordrows,bits=170):
    ctx.prec=bits;roots=fmpz_poly(h).complex_roots();n=len(h)-1
    assert len(roots)==n and all(e==1 for r,e in roots)
    rows=[(i,w['word']) for i,w in enumerate(wordrows) if w['unrestricted'] or h in w['support']]
    N=W['MODELS'][m]['torsion'];records=[];stats={'inadmissible':0,'excluded':0,'physical':0,'maximumCut':0}
    for i,(x,e) in enumerate(roots):
        for k in range(1,N//2+1):
            if math.gcd(k,N)>1:continue
            r=bound(m,k,bits,x,rows);stats['physical']+=1
            if r.get('inadmissible'):stats['inadmissible']+=1
            elif r['upper']<17:
                stats['excluded']+=1;stats['maximumCut']=max(stats['maximumCut'],r['upper'])
            else: records.append({'root':i,'pinPower':k,**r})
    return {'h':h,'words':len(rows),'bits':bits,**stats,'tails':records}
if __name__=='__main__':
    m=int(sys.argv[1]);a=int(sys.argv[2]);b=int(sys.argv[3]);D=json.loads((P/f'coordinates-{m}.json').read_text())
    assert not D['genericOpen'];rr=rows(m);o=[grade(m,h,rr) for h in D['support'][a:b]];out=Path(sys.argv[4]);t=out.with_suffix('.tmp')
    t.write_text(json.dumps({'model':m,'a':a,'b':min(b,len(D['support'])),'rows':o},separators=(',',':'))+'\n');t.replace(out)
    print(m,a,len(o),sum(r['physical'] for r in o),sum(len(r['tails']) for r in o))
