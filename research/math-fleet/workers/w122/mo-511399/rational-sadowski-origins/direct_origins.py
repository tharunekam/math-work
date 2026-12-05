from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from math import gcd,lcm,isqrt,prod
import sys,subprocess,json
from rational import generate,p as helper,root
from layout import source_dir,shape_sieve
sys.path.insert(0,str(source_dir))
from reverse_points import ball
p=Path(__file__).resolve().parent
def models(H,r,cap):
 old,rows,meta=generate(H);all_models={}
 for row in rows:
    words=row.split();e=tuple(map(Q,words[:3]))
    pts=[tuple(map(Q,words[7+2*i:9+2*i])) for i in range(3)]
    V=ball(e,pts,r)
    for sign in (1,-1):
      E=[sign*v for v in e];M=max(E)
      for O in (sign*z for z in V):
        if O<=M:continue
        ds=[O-z for z in E]
        h=Q(lcm(*(v.numerator for v in ds)),gcd(*(v.denominator for v in ds)))
        abc=tuple(sorted(int(h/z) for z in ds))
        assert gcd(*abc)==1
        all_models.setdefault(abc,(meta[tuple(map(int,e))][1],str(O),sign))
 selected=sorted(all_models,key=lambda a:(a[2],a[1],a[0]))[:cap]
 return len(meta),len(all_models),{k:all_models[k] for k in selected}
def run(H,r,cap,X):
 curves,N,models0=models(H,r,cap)
 complete=''.join(' '.join(map(str,k))+'\n' for k in models0)
 out=subprocess.run([str(shape_sieve()),str(X)],input=complete,text=True,capture_output=True,check=True)
 hist=Counter();keep=[]
 for ln in out.stdout.splitlines():
    abc,_,marks=json.loads(ln)
    for x,y in marks:assert y*y==prod(1+a*x for a in abc)
    hist[len(marks)]+=1;keep.append(dict(abc=abc,source=models0[tuple(abc)],marks=marks))
 hist[0]=len(models0)-len(keep)
 summary=dict(checked_t=curves,source_pool_radius=r,source_origin_triples=N,selected_count=len(models0),target_bound=X,max_selected_coefficient=max(a[2] for a in models0),histogram=hist,raw_scan_summary=out.stderr.strip(),marks=keep)
 (p/f'direct-{H}-{r}-{cap}-{X}.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
 print({k:v for k,v in summary.items() if k!='marks'},flush=True)
 for row in keep:
    if len(row['marks'])>=4:print(row,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
