"""Small-integer mixed-integer encoding of the full shared-pole problem."""
import warnings
from bridge_residues import *
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

def go_integer(C,labels,seconds,seed,overlap=True):
    start=time.monotonic();need=full_slots(C);roof=max(v for v,k in need)
    items=[];lo=[];hi=[];objective=[];aa=[];rrlo=[];rrhi=[];slot=defaultdict(list)
    cc=defaultdict(list);both=defaultdict(list);lw=defaultdict(list);fw=[];rv=[];rng=random.Random(seed)
    tab=caps_by_source(C)
    def variable(item,L=0,U=1,w=0):
        idx=len(items);items.append(item);lo.append(L);hi.append(U);objective.append(w);return idx
    def row(xs,L,U):aa.append(xs);rrlo.append(L);rrhi.append(U)
    def one(vs):row([(i,1) for i in vs],1,1)
    for u,d in need:
        if d:continue
        original=tab[u%8];period_dest=u+original[0]-original[1]
        for v in range(u%2,roof+1,2):
            if v==u or (v,1) not in need:continue
            i=variable(('edge',(u,v)),w=(-1 if v==period_dest else 0)+0.02*rng.random())
            slot[u,0].append(i);slot[v,1].append(i);both[min(u,v),max(u,v)].append(i)
            cc[(u+v)//2].append((i,Fraction(2,v-u)))
    for vs in both.values():
        if len(vs)>1:row([(i,1)for i in vs],0,1)
    for low in labels:
        for dr in (0,1):
            for u,k in need:
                if k!=dr or u%2!=1-dr:continue
                ed=(u,-low) if dr==0 else (-low,u)
                i=variable(('edge',ed),w=0.02*rng.random())
                slot[u,dr].append(i);lw[low,dr if overlap else -1].append(i)
                (fw if dr==0 else rv).append(i)
                frac=Fraction(2 if dr==0 else -2,low)
                cc[u+low].append((i,frac));cc[u-low].append((i,-frac))
    for vs in lw.values():row([(i,1)for i in vs],0,1)
    row([(i,1)for i in fw],3,3);row([(i,1)for i in rv],2,2)
    for dr in (0,1):
        xs=[]
        for u,k in need:
            if k!=dr or u%2!=1-dr:continue
            i=variable(('sink' if dr==0 else 'source',u))
            xs.append(i);slot[u,dr].append(i)
        one(xs)
    for sl in need:one(slot[sl])
    for cx,entries in cc.items():
        # Supply each exact congruence both as a small-coefficient integer row
        # and as a real zero row, useful to the solver's continuous relaxation.
        row([(i,float(z))for i,z in entries],0,0)
        M=math.lcm(*(z.denominator for i,z in entries))
        co={i:int(M*z)for i,z in entries}
        mods=moduli({i:abs(v)for i,v in co.items()},M)
        for m in mods:
            residue=[(i,(x+m//2)%m-m//2)for i,x in co.items()]
            residue=[(i,x) for i,x in residue if x]
            if not residue:continue
            lb=sum(min(v,0)for i,v in residue)//m
            ub=sum(max(v,0)for i,v in residue)//m
            z=variable(('aux',cx),lb,ub)
            row([*residue,(z,-m)],0,0)
    models=0;status='UNKNOWN';message=''
    while True:
        remaining=seconds-(time.monotonic()-start)
        if remaining<=0:break
        ai=[];aj=[];av=[]
        for i,r in enumerate(aa):
            for j,v in r:ai.append(i);aj.append(j);av.append(v)
        A=coo_matrix((av,(ai,aj)),shape=(len(aa),len(items))).tocsc()
        with warnings.catch_warnings():
            warnings.simplefilter('ignore')
            out=milp(np.array(objective),integrality=np.ones(len(items)),bounds=Bounds(lo,hi),
                constraints=LinearConstraint(A,rrlo,rrhi),options={'threads':1,'time_limit':remaining,
                'mip_max_improving_sols':1,'random_seed':seed,'mip_heuristic_effort':0.45})
        message=out.message
        if out.x is None:break
        active=[(i,t,x)for i,(t,x)in enumerate(items) if t!='aux' and out.x[i]>.5]
        src=next(x for i,t,x in active if t=='source');snk=next(x for i,t,x in active if t=='sink')
        es=[x for i,t,x in active if t=='edge']; models+=1
        info=verify(C,es,src,snk,overlap);nv=dict(frozen(C,roof+48)+es);avail=set(nv);cycles=[]
        while avail:
            x=next(iter(avail));path=[];inds={}
            while x in avail:
                avail.remove(x);inds[x]=len(path);path.append(x);x=nv[x]
            if x in inds:cycles.append(path[inds[x]:])
        if cycles:
            index={x:i for i,t,x in active if t=='edge'}
            for cyc in cycles:
                vs=[index[a,nv[a]]for a in cyc if (a,nv[a]) in index]
                row([(i,1)for i in vs],0,len(vs)-1)
            continue
        ports=strand_map(C,es,src,snk);status='SAT'
        target=HERE/f'bridge-integer-candidate-{C}-{seed}.json';target.write_text(
            json.dumps(dict(C=C,source=src,sink=snk,edges=es,ports=ports,**info),indent=2)+'\n')
        break
    rec=dict(C=C,labels=labels,seed=seed,models=models,status=status,vars=len(items),rows=len(aa),message=message,seconds=round(time.monotonic()-start,2))
    if status=='SAT':rec['witness']=str(target)
    return rec

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('Cs',type=int,nargs='+');p.add_argument('--K',type=int,default=9);p.add_argument('--seconds',type=int,default=12);p.add_argument('--seed',type=int,default=1);p.add_argument('--log',required=True);a=p.parse_args()
 for C in a.Cs:
    rec=go_integer(C,list(range(1,a.K+1)),a.seconds,a.seed)
    s=json.dumps(rec);print(s,flush=True)
    with open(a.log,'a')as f:print(s,file=f)
    if rec['status']=='SAT':break
