"""Check fixed five-chord boards whose sites all have at most two fresh spokes."""
from itertools import combinations,chain
from functools import lru_cache
from pathlib import Path
import json,runpy,sys
from flint import fmpz_poly,nmod_poly,fmpz
here=Path(__file__).resolve().parent
cover=runpy.run_path(str(here/'five-chord-weak-cover.py'))
weak=runpy.run_path(str(here/'weak-old-fibers.py'))
P=fmpz_poly
def grade(model,row,records):
    f=P(row['phase'])
    pins,D,old,k,norm,axes=cover['mod']['geometry'](model)
    @lru_cache(maxsize=None)
    def zero_co(c):return not(P(list(c))%f)
    def zero(t):return zero_co(tuple(map(int,t)))
    lines=[];tests=[]
    for x,y in axes:
        if any(zero(x*b-y*a) for a,b,*_ in lines):continue
        levels=[]
        for a,b in pins:
            z=-2*(a*x+k*b*y)
            if not any(zero(z-v) for v in levels):levels.append(z)
        if len(levels)>3:continue
        assert len(levels)==3
        A=norm(x,y)
        qp=[(v,D*D-h) for v in levels for h in old]+[(0*D,-D*D)]
        tests.extend([A,*[v*v-4*A*c for v,c in qp],*[c for v,c in qp]])
        for (v,c),(w,e) in combinations(qp,2):
            z=v-w;t=c-e
            tests.extend((z,t,A*t*t-v*t*z+c*z*z))
        lines.append((x,y,A,qp,sum(zero(a*y-b*x) for a,b in pins)))
    truth=[zero(g) for g in tests]
    initial=(1009,2017,2521,3373,7561,10009,15121,20161,65521,65537,131071,524287,998244353)
    for prime in chain(initial,(v for v in range(1201,60000,2) if v not in initial and fmpz(v).is_prime())):
        for rt,_ in nmod_poly(row['phase'],prime).roots():
            u=int(rt);v=lambda t:weak['ev'](t,u,prime)
            if [v(g)==0 for g in tests]!=truth:continue
            if not v(D) or len(set(map(v,old)))!=5 or any(not v(x) for x in old):continue
            if any(not v(records[i][2]) for i in row['off_line_words']):continue
            if any(not v(x*b-y*a) for (x,y,*_),(a,b,*_) in combinations(lines,2)):continue
            K=weak['Residue'](prime)
            Pts=[(v(x),v(y)) for x,y in pins]+[(0,0)]
            kinds=[() for _ in pins]+[tuple(range(len(lines)))]
            for i in row['off_line_words']:
                x,y,d,_=records[i];r=pow(v(d),-1,prime)
                Pts.append((v(x)*r%prime,v(y)*r%prime));kinds.append(())
            sizes=[]
            for j,(dx,dy,A,qp,occupied) in enumerate(lines):
                roots=[set(K.roots(v(A),v(b),v(c))) for b,c in qp]
                points=set.union(*roots[:-1])-roots[-1]-{0}
                sizes.append(len(points))
                for t in points:
                    Pts.append((K.scale(t,v(dx)),K.scale(t,v(dy))));kinds.append((j,))
            mx,large=weak['grade_subsets'](Pts,5,kinds,[z[-1] for z in lines],K,k)
            if all(b>=2 for a,b,c in large):
                return dict(phase=row['phase'],prime=prime,residue=u,weak_points=sizes,maximum=mx,large=large)
    return dict(phase=row['phase'],pending=True)
def run(path):
    d=json.loads(path.read_bytes());model=d['model']
    rec=cover['project'](model,return_records=True)
    chosen={tuple(f) for f in d['residual']}
    return dict(model=model,results=[grade(model,r,rec) for r in d['grades'] if tuple(r['phase']) in chosen])
if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1])),separators=(',',':')))
