"""Collect the isolated four-color angular frames and grade every nonalgebraic full-palette observer."""
from collections import Counter
from pathlib import Path
import json,random,runpy,sys
home=Path(__file__).resolve().parent
low=runpy.run_path(str(home/'six-marked-sample.py'))
ang=runpy.run_path(str(home/'low-angular-models.py'))
def models():
    total=Counter()
    def visit(R,d,n):
        if (d,n)==(0,4):total[ang['canon'](R,0)]+=1
    ang['src']['census'](visit)
    return [dict(dimension=0,palette=4,torsion=h,pins=P,flats=n) for (h,P),n in sorted(total.items())]
def run(M):
    from math import lcm
    from flint import fmpz
    rng=random.Random(132044);out=[]
    for i,model in enumerate(M):
        index=len(low['MODELS']);low['MODELS'].append(model);h=model['torsion']
        p=next(a for a in range(1+(1000000//h+1)*h,1500000,h) if fmpz(a).is_prime())
        for name,S,phi in low['charts'](dict(model,dimension=1)):
            hue=set()
            for u,v in low['PAIRS']:
                a,b=S[u];c,d=S[v];hue.add(str(((a-c)*(b-d))%phi))
            if len(hue)!=8:
                out.append(dict(model=i,chart=name,colors=len(hue),outcome='outside-full'));continue
            r=low['project'](index,name,S,phi,p,rng);r['model']=i;out.append(r)
    return out
if __name__=='__main__':
    path=Path(sys.argv[1]);M=json.loads(path.read_text()) if path.is_file() else models()
    path.write_text(json.dumps(M,separators=(',',':'))+'\n')
    out=run(M);Path(sys.argv[2]).write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(len(M),len(out),Counter(x['outcome'] for x in out),max(x.get('cap',0) for x in out))
