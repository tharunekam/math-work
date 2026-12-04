"""New search lane: exactly one certified ten-long-edge motif plus 3/4-edge pure HH neutral tiles.
All returned candidates verified with Fraction residues and exact graph walks.
MILP failures are scoped numerical solver outcomes, not mathematical nonexistence.
"""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import combinations
import argparse,json,math,time
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix, vstack

P=8
PACKET=[(10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12)]
RULE={a%P:(a,b)for a,b in PACKET}
MOTIF=[(-20,65),(-10,35),(-6,19),(-5,0),(-4,9),(4,-9),(10,-15),(25,-20),(40,-45),(49,-36)]

def slots(C):return {(u,k) for e in PACKET for k in (0,1) for u in range(C-e[k]-P,-1,-P)}
def occ(es):return [(a,0)for a,b in es if a>=0]+[(b,1)for a,b in es if b>=0]
def group_residue(es):
    res=defaultdict(F)
    for a,b in es:
        if min(a,b)>=0:res[a+b]+=F(2,b-a)
        else:
            assert max(a,b)>=0
            u,l,s=(a,-b,1)if b<0 else (b,-a,-1)
            res[2*(u+l)]+=F(2*s,l);res[2*(u-l)]-=F(2*s,l)
    return res

def check(C,es,sink):
    ss=occ(es);assert len(ss)==len(set(ss)) and set(ss)==slots(C)-{(sink,0)}
    assert len({a for a,b in es})==len({b for a,b in es})==len(es)
    assert all(a!=b and min(a,b)<0<=max(a,b) or a>=0 and b>=0 and a!=b for a,b in es)
    assert not any(group_residue(es).values())
    assert not any((b,a)in es for a,b in es)
    return cycles(C,es)

def cycles(C,es):
    roof=max(u for u,k in slots(C));limit=roof+P*max(abs(a-b)for a,b in PACKET)+1
    nxt=dict(es);fixed=set(es)
    for u in range(limit+1):
        a,b=RULE[(C-u)%P]
        if (u-C+a)//P>=0:
            assert u not in nxt;nxt[u]=u+a-b
    todo=set(nxt);ans=[]
    while todo:
        u=next(iter(todo));path=[];at={}
        while u in todo:todo.remove(u);at[u]=len(path);path.append(u);u=nxt[u]
        if u in at:
            es1=[(v,nxt[v])for v in path[at[u]:]if (v,nxt[v])in fixed]
            assert es1;ans.append(es1)
    return ans

def patterns(D):
    ans=set()
    for parity in (0,1):
        ds=list(range(2 if parity==0 else 1,D+1,2));S=set(ds);inv={d:F(1,d)for d in ds};rev={v:d for d,v in inv.items()}
        pairs=defaultdict(list)
        for a,b in combinations(ds,2):
            v=inv[a]+inv[b];pairs[v].append((a,b))
            c=rev.get(v)
            if c and c not in (a,b):ans.add(tuple(sorted((c,-a,-b))))
        for pp in pairs.values():
            for (a,b),(c,d)in combinations(pp,2):
                if len({a,b,c,d})==4:ans.add(tuple(sorted((a,b,-c,-d))))
        # one positive equals three negative (or reversal).
        for a,b,c in combinations(ds,3):
            d=rev.get(inv[a]+inv[b]+inv[c])
            if d and d not in (a,b,c):ans.add(tuple(sorted((d,-a,-b,-c))))
    return sorted(ans|{tuple(sorted(-d for d in x))for x in ans})

def construct(C):
    req=slots(C);roof=max(u for u,k in req);rows={v:i for i,v in enumerate(sorted(req))};n=len(rows);tiles=[];types=[];seen=set()
    assert sum(1-2*k for u,k in req)==1
    def add(es,kind):
        es=tuple(sorted(es));ss=occ(es)
        if len(ss)!=len(set(ss))or not set(ss)<=req or es in seen:return
        seen.add(es);tiles.append(es);types.append(kind)
    pats=patterns(roof)
    for ds in pats:
        D=max(map(abs,ds));p=D%2
        for s in range(D,2*roof-D+1,2):
            es=tuple(((s-d)//2,(s+d)//2)for d in ds)
            add(es,'HH')
    for k in range(1,roof//65+1):
        for t in range(roof-65*k+1):
            for refl in (False,True):
                for rev in (False,True):
                    es=[]
                    for a,b in MOTIF:
                        def f(x):return k*x if x<0 else t+k*(65-x if refl else x)
                        e=f(a),f(b);es.append(e[::-1]if rev else e)
                    add(es,'LONG10')
    nm=types.count('LONG10');assert nm
    sink_index={}
    for u,k in sorted(req):
        if k==0:
            sink_index[len(tiles)]=u;tiles.append(((u,u),));types.append('SINK')
    rr=[];cc=[]
    for j,(es,ty)in enumerate(zip(tiles,types)):
        if ty=='SINK':rr.extend((rows[(es[0][0],0)],n+1));cc.extend((j,j))
        else:
            for v in occ(es):rr.append(rows[v]);cc.append(j)
            if ty=='LONG10':rr.append(n);cc.append(j)
    A=csc_matrix((np.ones(len(rr)),(rr,cc)),shape=(n+2,len(tiles)));return A,tiles,types,sink_index,len(pats)

def run(C,seconds):
    start=time.monotonic();A,tiles,types,sinks,npats=construct(C);m=len(tiles);lb=np.ones(A.shape[0]);ub=lb.copy();nmodels=0;cuts=0;out={'C':C,'model_scope':'exactly one ten-edge neutral long tile; HH tiles of size 3 or 4 only; one outgoing sink','variables':m,'HH_tiles':types.count('HH'),'long_placements':types.count('LONG10'),'patterns':npats}
    while (left:=seconds-(time.monotonic()-start))>0:
        result=milp(np.zeros(m),integrality=np.ones(m),bounds=Bounds(0,1),constraints=LinearConstraint(A,lb,ub),options={'time_limit':left,'mip_rel_gap':0})
        out['solver_status']=int(result.status);out['message']=str(result.message)
        if result.x is None:break
        sel=[i for i,x in enumerate(result.x)if x>.5];assert sum(types[i]=='LONG10'for i in sel)==sum(types[i]=='SINK'for i in sel)==1
        sink=next(sinks[i]for i in sel if types[i]=='SINK');ed=set(e for i in sel if types[i]!='SINK'for e in tiles[i]);assert len(ed)==sum(len(tiles[i])for i in sel if types[i]!='SINK')
        # Reverse pair is a cycle, so check it as a cycle rather than excluding the numerical cover prematurely.
        ss=occ(ed);assert len(ss)==len(set(ss)) and set(ss)==slots(C)-{(sink,0)};assert not any(group_residue(ed).values());assert len({a for a,b in ed})==len({b for a,b in ed})==len(ed)
        cyc=cycles(C,ed);nmodels+=1
        if not cyc:
            assert check(C,ed,sink)==[];out['witness']={'C':C,'sink':sink,'edges':sorted(ed),'selected_long':next(tiles[i]for i in sel if types[i]=='LONG10')};break
        edge_to_tile={e:i for i in sel if types[i]!='SINK'for e in tiles[i]}
        for cy in cyc:
            ids=sorted({edge_to_tile[e]for e in cy});R=csc_matrix((np.ones(len(ids)),([0]*len(ids),ids)),shape=(1,m));A=vstack((A,R),format='csc');lb=np.append(lb,0);ub=np.append(ub,len(ids)-1);cuts+=1
    out['degree_covers']=nmodels;out['cycle_cuts']=cuts;out['elapsed_seconds']=round(time.monotonic()-start,3);return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('C',type=int);p.add_argument('--seconds',type=float,default=20);a=p.parse_args();r=run(a.C,a.seconds);print(json.dumps(r,separators=(',',':')),flush=True);Path(__file__).with_name(f'milp-{a.C}.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
