"""Extend the two ends of a rational edge obtained on a symmetric triple."""
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm,isqrt
from pathlib import Path
import argparse,json,sys
base=Path(__file__).resolve().parent.parent
eng=next(d for d in (base/'four-cycle',base/'square-units') if (d/'cycle_ratios.py').exists())
sys.path.insert(0,str(eng))
from cycle_ratios import orderings,plan,qroot,run

def schedule(columns,marks):
    choices=[]
    for t in marks:
        roots=[qroot(t+b) for b in columns]
        assert all(v is not None for v in roots)
        M=lcm(*(r.denominator for r in roots));raw=[int(r*M) for r in roots];g=gcd(*raw)
        scale=F(M,g);rr=[r//g for r in raw]
        cost=sum(plan(rr,i)[-1] for i in orderings(4))
        choices.append((cost,t,scale,rr))
    cost,t,scale,rr=min(choices)
    marks0=[str(scale*qroot(r+columns[0])) for r in marks]
    return [marks0,rr,dict(scale=str(scale),anchor=str(t),original_columns=list(map(str,columns)),original_rows=list(map(str,marks)),cost=cost)]

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('search',type=Path);p.add_argument('engine',type=Path);p.add_argument('out',type=Path)
    args=p.parse_args();args.out.mkdir(exist_ok=True)
    edges=[(row['triangle'],list(map(F,e))) for row in json.loads(args.search.read_bytes())['receipts'] for e in row['edges']]
    for i,(z,(u,v)) in enumerate(edges):
        s=[F(2*a*a) for a in z]
        seeds=[schedule(s+[a],s+[b]) for a,b in [(u,v),(v,u)]]
        f=args.out/f'seed-{i}.json';f.write_text(json.dumps(seeds,indent=2)+'\n')
        result=[]
        for k,(_,_,meta) in enumerate(seeds,1):
            o=args.out/f'edge-{i}-{k}.json'
            if o.exists():r=json.loads(o.read_bytes())
            else:
                r=run(f,k,args.engine,());o.write_text(json.dumps(r,separators=(',',':'))+'\n')
            scale=F(meta['scale']);t=F(meta['anchor'])
            result.append({F(n,d)/scale**2+t for n,d,labels in r['additional_rows']})
        witnesses=[]
        for a,b in product(*result):
            if qroot(a+b) is not None:
                rows=s+[v,a];cols=s+[u,b]
                assert all(qroot(x+y) is not None for x in rows for y in cols)
                witnesses.append([list(map(str,rows)),list(map(str,cols))])
        report=dict(triangle=z,edge=list(map(str,[u,v])),extra_neighbors=[list(map(str,sorted(v))) for v in result],witnesses=witnesses)
        (args.out/f'recovery-{i}.json').write_text(json.dumps(report,indent=2)+'\n');print(report,flush=True)
if __name__=='__main__':main()
