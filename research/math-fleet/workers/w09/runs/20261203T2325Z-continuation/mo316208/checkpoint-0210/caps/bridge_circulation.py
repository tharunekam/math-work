"""Find neutral motifs consisting solely of long arcs by weighted pole circulation."""
from bridge_cp import cp_model
from bridge_residues import moduli
from bridge_local_cp import poles
from collections import defaultdict
from fractions import Fraction
import argparse,math,json,time
from pathlib import Path

def search(N,seconds,max_arcs=None,previous=(),seed=33):
    m=cp_model.CpModel();out=defaultdict(list);net=defaultdict(list);pairs=defaultdict(list);vs={};whole=[]
    for a in range(N):
        for b in range(a+1,N+1):
            l=b-a;u=a+b
            for s in (1,-1):
                v=m.new_bool_var('');vs[a,b,s]=v;whole.append(v)
                out['low',l,s].append(v);out['high',u,s].append(v);pairs[a,b].append(v)
                net[a].append((v,-s,l));net[b].append((v,s,l))
    for group in [*out.values(),*pairs.values()]:m.add_at_most_one(group)
    for u,ch in net.items():
        xs=[v for v,s,l in ch];M=math.lcm(*(l for v,s,l in ch));ws=[s*(M//l)for v,s,l in ch]
        if sum(map(abs,ws))<2**60:m.add(cp_model.LinearExpr.weighted_sum(xs,ws)==0)
        for md in moduli(dict(enumerate(map(abs,ws))),M):
            co=[(w+md//2)%md-md//2 for w in ws];bd=sum(map(abs,co))//md+1;q=m.new_int_var(-bd,bd,'')
            m.add(cp_model.LinearExpr.weighted_sum(xs,co)==q*md)
        on=m.new_bool_var('');m.add(sum(xs)>=3*on);m.add(sum(xs)<=len(xs)*on)
        if u==0:m.add(on==1)
    if max_arcs:m.add(sum(whole)<=max_arcs)
    for sol in previous:
        ids=[]
        for a,b in sol:
            u,l,sign=(a,-b,1) if b<0 else (b,-a,-1)
            ids.append(vs[(u-l)//2,(u+l)//2,sign].Not())
        m.add_bool_or(ids)
    engine=cp_model.CpSolver();engine.parameters.max_time_in_seconds=seconds;engine.parameters.num_workers=1;engine.parameters.random_seed=seed
    status=engine.status_name(engine.solve(m));rec={'max_low':N,'solver':'OR-Tools CP-SAT','status':status,'seconds':engine.wall_time}
    if status in ('FEASIBLE','OPTIMAL'):
        es=[(a+b,-(b-a)) if s>0 else (-(b-a),a+b) for (a,b,s),v in vs.items() if engine.value(v)];ss=defaultdict(Fraction)
        for e in es:
            for z,w in poles(e):ss[z]+=w
        assert not any(ss.values());rec['edges']=es
    return rec
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('Ns',type=int,nargs='+');p.add_argument('--seconds',type=float,default=18);p.add_argument('--out',required=True);a=p.parse_args()
    for n in a.Ns:
      r=search(n,a.seconds);s=json.dumps(r);print(s,flush=True)
      with open(a.out,'a')as f:print(s,file=f)
      if 'edges'in r:break
