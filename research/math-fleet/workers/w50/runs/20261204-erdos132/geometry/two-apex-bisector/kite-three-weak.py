"""Weak and collinear full-observer charts for the four one-parameter three-color kite families."""
import json,runpy,sys
from pathlib import Path
from random import Random
from itertools import combinations
from flint import nmod_poly
home=Path(__file__).resolve().parent
base=runpy.run_path(str(home/'kite-five-marked.py'));R=base['R'];t,v,w=R.gens();Z=R.constant(0);I=R.constant(1)
def frames():
    for name,A,B,D,phi,poly in [('radius',w,t,I,w*w+3,[3,0,1]),('step',t,t+2*w,I,w*w+1,[1,0,1]),
        ('opposite',t,-t,I,w-1,[-1,1]),('side',t*t+1,2*t*t,2*t,w-1,[-1,1])]:
        red=lambda a:a%phi
        P=[(Z,Z),(2*D,2*D),(red(D+A),red(D-A)),(red(D+B),red(D-B))]
        pairs=list(combinations(range(4),2));rep={}
        for i,j in pairs:
            x,y=P[i];u,s=P[j];e,f=red(x-u),red(y-s);rep.setdefault(str(red(e*f)),(e,f))
        assert len(rep)==3
        root=min(int(x) for x,e in nmod_poly(poly,1000081).roots())
        for i,(x,y) in enumerate(P):
            for l,(e,f) in enumerate(rep.values()):
                yield name,f'circle-{i}-{l}',[(red(v*A),red(v*B)) for A,B in P]+[(red(v*x+e*v*v),red(v*y+f))],phi,root
        for i,j in pairs:
            (x,y),(u,s)=P[i],P[j];a,b,c=red(s-y),red(u-x),red(u*s-x*y)
            yield name,f'axis-{i}-{j}',[(red(b*A),red(b*B)) for A,B in P]+[(red(b*v),red(c-a*v))],phi,root
            yield name,f'line-{i}-{j}',P+[(red(x+v*(u-x)),red(y+v*(s-y)))],phi,root
if __name__=='__main__':
    rng=Random(132423);path=Path(sys.argv[1]);p=1000081
    data=json.loads(path.read_text()) if path.is_file() else [];done={(r['model'],r['chart']) for r in data}
    for name,chart,S,phi,root in frames():
        if (name,chart) in done:continue
        for attempt in range(15):
            a,b=rng.randrange(3,p),rng.randrange(3,p);ev=lambda f:int(f(a,b,root))%p
            try:result=base['grade'](S,phi,p,ev);break
            except ArithmeticError:continue
        else:raise ArithmeticError((name,chart))
        data.append(dict(model=name,chart=chart,p=p,t=a,v=b,w=root,**result))
        tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(data,separators=(',',':'))+'\n');tmp.replace(path)
        print(name,chart,result['order_bound'],flush=True)
