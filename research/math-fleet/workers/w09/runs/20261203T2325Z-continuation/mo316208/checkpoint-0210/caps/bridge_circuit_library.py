from bridge_circulation import search
import time,json,random,argparse
from pathlib import Path
def main(a):
    start=time.monotonic();known={};circs={};skip=set();rng=random.Random(a.seed)
    while time.monotonic()-start<a.time:
        cases=[(n,k)for n in [12,15,16,18,20,22,24,27,30] for k in [8,10,12,14,16] if (n,k) not in skip]
        if not cases:break
        n,k=rng.choice(cases);ps=known.setdefault(n,[]);res=search(n,min(a.per,a.time+start-time.monotonic()),k,ps,rng.randrange(100000));st=res['status']
        if st=='INFEASIBLE':skip.add((n,k))
        if 'edges' not in res:continue
        es=[tuple(e)for e in res['edges']];ps.append(es)
        us=[max(e)for e in es];m0=min(us);m1=max(us)
        def norm(s,r):
            z=[]
            for a,b in es:
                u,l,fw=(a,-b,True)if b<0 else (b,-a,False);x=u-m0 if s==1 else m1-u
                z.append((x,-l) if fw^r else (-l,x))
            return tuple(sorted(z))
        rep=min(norm(s,r)for s in (1,-1)for r in (True,False))
        if rep in circs:continue
        circs[rep]=1
        with open(a.out,'a')as f:print(json.dumps({'edges':rep,'size':len(es),'span':m1-m0,'max_l':max(-min(e)for e in es)}),file=f)
        print(n,k,len(es),len(circs),flush=True)
    print(json.dumps({'found':len(circs),'seconds':round(time.monotonic()-start,2)}),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--time',type=float,default=100);p.add_argument('--per',type=float,default=4);p.add_argument('--seed',type=int,default=79);p.add_argument('--out',required=True);main(p.parse_args())
