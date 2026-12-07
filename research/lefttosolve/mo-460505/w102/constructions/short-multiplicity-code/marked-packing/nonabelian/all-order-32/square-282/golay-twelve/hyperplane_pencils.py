"""Count required host planes in the 39 ambient hyperplanes whose linear part annihilates U."""
import json,itertools
from pathlib import Path
from check_medium_quotients import code,vec
from check_five_pencils import ray,pts
ROOT=Path(__file__).resolve().parent
C=json.loads((ROOT/'golay-support.json').read_bytes())['projective_ray_numbers']
def evaluate(seed,maxima):
    B=seed['medium'];T=pts(seed['T']);record=[]
    for n in range(1,27):
        if ray(n)!=n:continue
        def dot(q):return sum(i*j for i,j in zip(vec(n),vec(q)))%3
        for c in [0,1,2]:
            u=lambda q:dot(q)==c
            lights=sum(dot(h//27)==0 for h in C[3:]);hasB=dot(B//27)==0;m=sum(u(x) for x in T)
            # pivot z contributes weight12 only in c=0. Every element of Q lies in each hyperplane.
            W=15+lights+3*hasB+3*m+12*(c==0)
            p=(W-24)//3;assert W==24+3*p
            def inside(b):return all(u(x) for x in pts(b))
            A=sum(inside(b) for b in seed['A_triples'])+int(hasB and inside(seed['AB_pair']))
            onlyB=int(hasB)*(sum(inside(b)for b in seed['B_triples'])+sum(inside(b)for b in seed['B_pairs']))
            bymax=[sum(inside(b)for b in row[:-1])for row in maxima] # unique B pairs counted with B
            known=1+A+onlyB+sum(bymax)
            record.append([n,c,W,p,known,A,onlyB,bymax])
    return record
if __name__=='__main__':
    seeds=json.load(open(ROOT/'medium-seeds.json'));arr=json.load(open(ROOT/'five-pencil-witnesses.json'));out=[]
    for s,x in zip(seeds,arr):
        r=evaluate(s,x['three_maximum_pencils']);b=[row for row in r if row[4]>row[3]]
        print(s['medium'],s['class'],len(b),max(q[4]-q[3]for q in r),flush=True);out.append(b)
    (ROOT/'hyperplane-witnesses.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
