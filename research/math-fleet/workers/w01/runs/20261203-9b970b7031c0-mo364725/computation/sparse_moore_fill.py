"""Search acyclic completions of the DKM two-Moore seed without losing its
integral 2-tree obstruction. All matrices and cycle pairings are integral.
Unresolved samples are not claimed as counterexamples.
"""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import random,sys,json
import numpy as np
from scipy.linalg import null_space
from filled_moore import source_target


def geometry():
    _,Fraw,_=source_target();vertices=sorted({i for t in Fraw for i in t});tris=list(combinations(vertices,3));ind={s:i for i,s in enumerate(tris)};fac=list(combinations(vertices,4));tet=[tuple(ind[t[:i]+t[i+1:]] for i in range(4)) for t in fac];F={ind[t] for t in Fraw}
    edges=list(combinations(vertices,2));eid={e:i for i,e in enumerate(edges)};d=np.zeros((len(edges),len(Fraw)),dtype=int)
    for j,t in enumerate(Fraw):
        for i in range(3):d[eid[t[:i]+t[i+1:]],j]=(-1)**i
    basis=null_space(d);assert basis.shape[1]==1
    w=np.round(basis[:,0]*(2/np.min(np.abs(basis[:,0])))).astype(int);assert np.all(d@w==0) and set(abs(w))=={2,3}
    z={ind[t]:int(a) for t,a in zip(Fraw,w)}
    return vertices,tris,F,tet,z


def fixed_graph(vertices,tris,F,rng):
    edges={e for j in F for e in combinations(tris[j],2)};allE=set(combinations(vertices,2));todo=allE-edges;F=set(F)
    while todo:
        avail=[]
        for j,t in enumerate(tris):
            miss=[e for e in combinations(t,2) if e not in edges]
            if len(miss)==1:avail.append((j,miss[0]))
        j,e=rng.choice(avail);F.add(j);edges.add(e);todo.remove(e)
    return F


def reduce_cycle(z,T,tet,rng):
    # In a maximal triangle tree corresponding to this elimination, a final
    # coefficient 1 certifies success. Restrict to free pivots so no branch
    # creates fill in the later tetrahedron boundary rows.
    z=z.copy();un=set(T);support=defaultdict(set)
    for t in T:
        for f in tet[t]:support[f].add(t)
    while un:
        opts=[(f,next(iter(ts))) for f,ts in support.items() if len(ts)==1]
        if not opts:return 'unknown'
        rng.shuffle(opts);best=None;score=-1
        for f,t in opts:
            u=z.get(f,0)*(-1)**tet[t].index(f)
            if u:
                new=[z.get(g,0)-u*(-1)**i for i,g in enumerate(tet[t]) if g!=f]
                if any(abs(a)==1 and len(support[g])==1 for a,g in zip(new,[g for g in tet[t] if g!=f])):return 'unit'
                prio=3 if any(abs(a)==1 for a in new) else (2 if any(0<abs(a)<abs(u) for a in new) else 1)
            else:prio=0
            if prio>score:score=prio;best=f,t,u
        f,t,u=best
        for i,g in enumerate(tet[t]):
            if u:z[g]=z.get(g,0)-u*(-1)**i
            support[g].remove(t)
        del support[f];z.pop(f,None);un.remove(t)
    return 'unit' if any(abs(v)==1 for v in z.values()) else 'unknown'


def run(trials,seed,depth=60):
    V,tris,Fraw,tet,z=geometry();rng=random.Random(seed);static=Counter();K=list(range(len(tet)))
    for it in range(trials):
        F=fixed_graph(V,tris,Fraw,rng);T=[];ell={f:0 for f in F};a=next(f for f,v in z.items() if abs(v)==3);b=next(f for f,v in z.items() if abs(v)==2);ell[a]=z[a]//3;ell[b]=-z[b]//2;assert sum(ell[f]*v for f,v in z.items())==1
        for stage in range(depth):
            options=[];known=[]
            for i,t in enumerate(tet):
                m=[f for f in t if f not in F]
                if len(m)==1:options.append((i,m[0]));
                if not m and abs(sum((-1)**j*ell[f] for j,f in enumerate(t)))==1:known.append(i)
            if known:
                static['kill_available']+=1
                if any(reduce_cycle(z,T,tet,rng)=='unit' for _ in range(16)):static['unit_at_kill']+=1
                else:
                    out=Path(__file__).parent/f'moore-fill-interesting-{seed}-{it}.json';out.write_text(json.dumps({'F':sorted(F),'T_expand':T,'T_kill':known,'initial_cycle':z,'seed':seed,'iter':it},indent=1));print('CANDIDATE',out,flush=True);static['unresolved_kill']+=1
                break
            rng.shuffle(options);picked=None
            for i,f in options[:24]:
                if i in T:continue
                if any(reduce_cycle(z,T+[i],tet,rng)=='unit' for _ in range(2)):
                    static['pruned']+=1;continue
                picked=i,f;break
            if picked is None:static['stalled']+=1;break
            i,f=picked;t=tet[i];j=t.index(f);ell[f]=-(-1)**j*sum((-1)**k*ell[g] for k,g in enumerate(t) if g!=f);F.add(f);T.append(i);static['expansions']+=1
        if (it+1)%4==0:print(it+1,dict(static),flush=True)
    print('final',dict(static),flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 20,int(sys.argv[2]) if len(sys.argv)>2 else 364725,int(sys.argv[3]) if len(sys.argv)>3 else 60)
