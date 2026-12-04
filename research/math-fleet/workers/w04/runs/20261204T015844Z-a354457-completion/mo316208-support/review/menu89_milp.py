"""Construct a full C181 cap conditional on the already verified 89-score low interface."""
import argparse,hashlib,json,time
from collections import Counter,defaultdict
from math import lcm
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from paired_audit import acyclic,context,group
from reconstruct_general import residues,verified_cap
from reciprocal_obstruction import is_zero_function
from direct_geometry import doubled_terms
H=Path(__file__).parent

def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=float,default=60);p.add_argument('--seed',type=int,default=912);p.add_argument('--output',type=Path,required=True);p.add_argument('--lp',action='store_true');a=p.parse_args()
    start=time.monotonic();pre,tail,O,I,_,out,inc,reps=context();fixed=pre+tail;E=list(map(tuple,json.loads((H/'C181-menu89-direct-pool.json').read_bytes())))
    cs={u:group(u,1,True) for u in range(3,184,2) if all(x in out and y in inc and y!=143 for x,y in group(u,1,True)) and acyclic(fixed+group(u,1,True))}
    orig=json.loads((H.parent/'search/C181-direct-long.incumbent.json').read_bytes());W=set(map(tuple,orig['direct_edges']));flags=E+list(cs);n=len(flags)
    M=defaultdict(Counter);lo={};hi={};poles=defaultdict(dict);routes=defaultdict(list);graphs=[]
    def bound(k,l,h):lo[k]=l;hi[k]=h
    for u in O:bound(('o',u),0,1)
    for v in I:bound(('i',v),int(v!=143),int(v!=143))
    for u in [2,6,28]:bound(('o',-u),1,1)
    for v in [10,16,38]:bound(('i',-v),1,1)
    bound('center',1,1)
    for j,k in enumerate(flags):
        es=[k] if isinstance(k,tuple) else cs[k];graphs.append(es)
        for x,y in es:
            if ('o',x) in lo:M['o',x][j]+=1
            if ('i',y) in lo:M['i',y][j]+=1
            routes[reps[x],reps[y]].append(j)
        if isinstance(k,tuple):
            for t,w in doubled_terms(k):poles[t][j]=w
        else:M['center'][j]=1
    for t,ws in poles.items():
        l=lcm(*(w.denominator for w in ws.values()));key=('pole',t);bound(key,0,0)
        for j,w in ws.items():M[key][j]=int(l*w)
    for (x,y),ids in routes.items():
        if (y,x) in routes and x<y:
            key=('digon',x,y);bound(key,0,1)
            for j in set(ids+routes[y,x]):M[key][j]=1
    def cuts(x):
        picked=np.flatnonzero(x>.5);sucs={};syms={}
        for j in picked:
            for src,dst in graphs[j]:
                s,e=reps[src],reps[dst];assert s not in sucs;sucs[s]=e;syms[s]=j
        closed=[];seen=set()
        for v in sucs:
            path=[]
            while v in sucs and v not in seen:seen.add(v);path.append(v);v=sucs[v]
            if v in path:closed.append(tuple(sorted({syms[u] for u in path[path.index(v):]})))
        return closed
    options={'time_limit':a.seconds,'mip_rel_gap':0,'threads':1,'random_seed':a.seed,'disp':False};c=np.array([0 if k in W or k==orig['center'] else 1 for k in flags],dtype=float)
    rng=np.random.default_rng(a.seed);c+=rng.uniform(0,.001,n);records=[]
    for it in range(12):
        keys=list(lo);rr=[];cc=[];dd=[]
        for i,k in enumerate(keys):
            for j,w in M[k].items():rr.append(i);cc.append(j);dd.append(w)
        mat=coo_matrix((dd,(rr,cc)),shape=(len(keys),n)).tocsc()
        cons=LinearConstraint(mat,np.array([lo[k] for k in keys]),np.array([hi[k] for k in keys]))
        rem=a.seconds+start-time.monotonic()
        if rem<=0:break
        options['time_limit']=rem
        res=milp(c,integrality=np.zeros(n) if a.lp else np.ones(n),bounds=Bounds(np.zeros(n),np.ones(n)),constraints=cons,options=options)
        rec={'status':res.status,'message':res.message,'variables':n,'constraints':len(keys),'seconds':time.monotonic()-start,'objective':float(res.fun) if res.fun is not None else None};records.append(rec)
        print(rec,flush=True)
        if res.x is None:break
        if a.lp:
            cand=sorted([(float(v),j) for j,v in enumerate(res.x) if v>1e-8],reverse=True)
            rec.update(fractional_count=sum(v<1-1e-8 for v,j in cand),positive=[(v,flags[j])for v,j in cand]);break
        assert max(abs(res.x-res.x.round()))<1e-5
        chosen=np.flatnonzero(res.x>.5);cap=pre+[e for j in chosen for e in graphs[j]]
        assert not residues(cap) and is_zero_function(cap)
        cycles=cuts(res.x);rec.update(cycles=cycles,selected_center=[int(flags[j])for j in chosen if not isinstance(flags[j],tuple)],actual_edges=cap)
        if not cycles:
            oo=set(range(187))-{u for u,v in cap+tail};ii=set(range(187))-{v for u,v in cap+tail};sink,=oo;source,=ii
            assert source==143 and verified_cap(181,cap,source,sink)
            rec.update(complete=True,C=181,source=source,sink=sink,edges=cap);break
        for j,ids in enumerate(cycles):
            key=('cycle',it,j);bound(key,0,len(ids)-1)
            for cidx in ids:M[key][int(cidx)]=1
    a.output.write_text(json.dumps(records,indent=2,default=lambda x:int(x))+'\n')
if __name__=='__main__':main()
