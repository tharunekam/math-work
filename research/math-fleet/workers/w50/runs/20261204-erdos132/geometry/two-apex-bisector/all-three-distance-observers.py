"""Faithful weak and full observer grades on all six remaining three-color pin families."""
from pathlib import Path
from itertools import combinations
from random import Random
import runpy,json,sys

home=Path(__file__).resolve().parent
models=runpy.run_path(str(home/'three-distance-frames.py'))
grade_weak=runpy.run_path(str(home/'kite-five-marked.py'))['grade']
grade_full=runpy.run_path(str(home/'kite-three-strong.py'))['grade']
mode=sys.argv[1]
out=Path(sys.argv[2])
rng=Random(132777)
p=1000081
data=json.loads(out.read_text()) if out.exists() else []
done={(r['model'],r['chart']) for r in data}
for name,(P,phi) in models['MODELS'].items():
    charts=models['weak_frames'](P,phi) if mode=='weak' else [('full',P)]
    for chart,S in charts:
        if (name,chart) in done:continue
        hues=[]
        for A,B in combinations(S,2):
            h=((A[0]-B[0])*(A[1]-B[1]))%phi
            if h not in hues:hues.append(h)
        if mode=='weak' and len(hues)==5:
            assert chart.startswith('axis-') or chart.startswith('line-')
            row=dict(model=name,chart=chart,colors=5,case='two-transcendental-spokes')
        else:
            for attempt in range(60):
                phase,xi=rng.randrange(2,p),rng.randrange(2,p)
                try:
                    root=models['residue'](phi,p,phase)
                    if mode=='weak':
                        g=grade_weak(S,phi,p,lambda f:int(f(root,phase,xi))%p)
                    elif mode=='full':
                        g=grade_full(name,p,phase,xi,(P,phi,models['v'],root))
                    else:raise ValueError(mode)
                    break
                except ArithmeticError:continue
            else:raise ArithmeticError(('no faithful prime fiber',name,chart))
            row=dict(g,model=name,chart=chart,p=p,phase=phase,second=xi,root=root)
        data.append(row)
        tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(data,separators=(',',':'))+'\n');tmp.replace(out)
        print(name,chart,row.get('order_bound',row.get('case')),flush=True)
