"""Exact fixed-angle phase masks for uncalibrated five-chord weak-line seeds."""
from fractions import Fraction
from itertools import combinations,product,chain
from pathlib import Path
import json,runpy,sys
from flint import fmpz,nmod_poly
here=Path(__file__).resolve().parent
A=runpy.run_path(str(here/'angular-pencil-field.py'))
models=runpy.run_path(str(here/'five-chord-models.py'))
fixed=runpy.run_path(str(here/'calibrated-fixed-angles.py'))
def grade(model,phase):
    K=A['Pencil'](phase);E=K.coeff
    f=K.f
    pin,D,old,k,nm,axes=models['geometry'](model)
    pin=[(E(x),E(y)) for x,y in pin];D=E(D);old=list(map(E,old));ds=D*D%f
    weak=[]
    for x0,y0 in axes:
        x,y=E(x0),E(y0)
        if any(not ((x*b-y*a)%f) for a,b,_ in weak):continue
        levels=[]
        for a,b in pin:
            z=-2*(a*x+k*b*y)%f
            if z not in levels:levels.append(z)
        if len(levels)==3:weak.append((x,y,levels))
        assert len(levels)>=3
    add,sub,mul,by,C=K.add,K.sub,K.mul,K.scalar,K.const
    def norm(x,y):return add(mul(x,x),by(mul(y,y),k))
    def dist(p,q):return norm(sub(p[0],q[0]),sub(p[1],q[1]))
    marks=[(C(x),C(y)) for x,y in pin]
    (x,y),(b,c),(e,g)=pin[:3]
    L=2*(b-x);M=2*k*(c-y);N=2*(e-x);V=2*k*(g-y)
    iv=K.inverse((L*V-M*N)%f)
    L,M,N,V=[z*iv%f for z in (L,M,N,V)]
    def printpoly(p):return [[str(x) for x in q] for q in p]
    axes_out=[]
    for axis,(dx,dy,levels) in enumerate(weak):
        m=(dx*dx+k*dy*dy)%f
        hues=[C(h) for h in old]+[[ds,z,m] for z in levels]
        seed=([K.zero,dx],[K.zero,dy])
        seed=tuple(K.trim(list(z)) for z in seed)
        common=[*hues,*(sub(a,b) for a,b in combinations(hues,2)),sub(norm(*seed),C(ds))]
        assert all(common)
        masks=[];wild=[]
        for a,b,c in product(range(8),repeat=3):
            if a==b==c:continue
            word=(a*8+b)*8+c
            u,v=sub(hues[a],hues[b]),sub(hues[a],hues[c])
            X,Y=sub(by(u,V),by(v,M)),sub(by(v,L),by(u,N));p=X,Y
            extra=norm(X,Y)
            guard=[extra,sub(extra,C(ds)),dist(p,seed)]
            if not all(guard):continue
            cap=K.sf(sub(dist(p,marks[0]),hues[a]))
            for t in marks[3:]+[seed]:
                if len(cap)==1:break
                z=dist(p,t);cap=K.restrict(cap,[sub(z,h) for h in hues])
            if len(cap)==1:continue
            if not cap:
                wild.append(word);continue
            for g in common+guard:
                cap=K.quot(cap,K.gcd(cap,g))
                if len(cap)==1:break
            if len(cap)>1:masks.append((cap,word))
        atoms=K.atoms(masks)
        survivors=[(q,ids|set(wild)) for q,ids in atoms if len(ids|set(wild))>=10]
        out=dict(axis=axis,wild=wild,nontrivial=len(masks),atoms=len(atoms),survivors=[])
        if len(wild)>=10:out['pending_generic']=True
        def evq(q,u,p):
            val=0
            for x in reversed(list(q)):
                z=Fraction(str(x))
                val=(val*u+z.numerator*pow(z.denominator,-1,p))%p
            return val
        for atom,ids in survivors:
            receipt=None
            primes=(1009,2017,2521,3373,7561,10009,15121,20161,65521,65537,131071,524287,998244353)
            for p in chain(primes,(v for v in range(1201,40000,2) if v not in primes and fmpz(v).is_prime())):
                if not int(phase[-1])%p:continue
                for root,_ in nmod_poly(phase,p).roots():
                    u=int(root)
                    try:
                        ev=lambda z:evq(z,u,p)
                        cv=[ev(x) for x in atom]
                        pts=[(ev(a),ev(b)) for a,b in pin]
                        if any(((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))%p==0 for a,b,c in combinations(pts,3)):continue
                        vlist=nmod_poly(cv,p).roots()
                        if len(vlist)!=len(atom)-1:continue
                        R=fixed['Residue'](p);grades=[]
                        for t,_ in vlist:
                            r=int(t);S=(ev(dx)*r%p,ev(dy)*r%p)
                            H=[sum(ev(a)*pow(r,j,p) for j,a in enumerate(q))%p for q in hues]
                            if len(set(H))!=8 or 0 in H:break
                            G=fixed['board_grade'](pts,S,H,k,R,ids)
                            if G is None or any(b<2 for a,b,c in G['large']):break
                            grades.append(dict(seed=r,**G))
                        else:receipt=dict(prime=p,residue=u,grades=grades)
                    except ValueError:continue
                    if receipt:break
                if receipt:break
            out['survivors'].append(dict(atom=printpoly(atom),words=sorted(ids),**(receipt or {'pending':True})))
        axes_out.append(out)
    return dict(model=model,phase=phase,axes=axes_out)
def run(root,files):
    for name in files:
        d=json.loads((root/name).read_bytes())
        out=root/f"weak-{d['model']}";out.mkdir(exist_ok=True)
        for j,phase in enumerate(d['residual']):
            path=out/f'{j}.json'
            if path.exists():continue
            result=grade(d['model'],phase)
            tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(result,separators=(',',':'))+'\n');tmp.replace(path)
            print(d['model'],j,[(a['nontrivial'],len(a['wild']),len(a['survivors'])) for a in result['axes']],flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),sys.argv[2:])
