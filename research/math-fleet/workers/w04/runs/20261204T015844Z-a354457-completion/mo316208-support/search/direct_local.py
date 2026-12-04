"""Reoptimize selected high-port neighborhoods against exact residual pole coefficients."""
import argparse,json,random,time
from collections import defaultdict
from pathlib import Path
from direct_long import prepare,cp_model
from three_bridge import pole_table
from translated_sat import cycle_sets


def solve(data,center,pins,suggested,force,seconds,seed):
    C,prefix,bulk,O,I,primary,all_edges,tables,stats=data
    frozen=primary[center]+list(pins);original=frozen[:]
    # Contraction starts from the already computed fixed-prefix components.
    parents={}
    def root(v):
        if v not in parents:parents[v]=v
        if parents[v]!=v:parents[v]=root(parents[v])
        return parents[v]
    for a,b in frozen:
        x,y=root(O[a]),root(I[b]);assert x!=y;parents[x]=y
    out={a:root(c)for a,c in O.items()if a not in {v for v,z in frozen}};inc={b:root(c)for b,c in I.items()if b not in {z for v,z in frozen}};labels={c:i+1 for i,c in enumerate(sorted(set(out.values())|set(inc.values())))}
    out={a:labels[c]for a,c in out.items()};inc={b:labels[c]for b,c in inc.items()}
    m=cp_model.CpModel();choices={e:m.new_bool_var('')for e in all_edges if e[0] in out and e[1] in inc and out[e[0]]!=inc[e[1]]};byO=defaultdict(list);byI=defaultdict(list);routes=[]
    if force is not None:
        if force not in choices:return None
        m.add(choices[force]==1)
    hh=[];F=[];R=[]
    for (a,b),v in choices.items():
        byO[a].append(v);byI[b].append(v);routes.append((out[a],inc[b],v));(hh if min(a,b)>=0 else F if a>=0 else R).append(v)
        if a<b and (b,a)in choices:m.add_at_most_one(v,choices[b,a])
    for s,(l,ws)in tables.items():
        needed=-sum(w for e,w in ws.items()if e in pins);terms=[(choices[e],w)for e,w in ws.items()if e in choices]
        if not terms and needed:return None
        if terms:m.add(sum(v*w for v,w in terms)==needed)
    pinnedF=sum(b<0 for a,b in pins);pinnedR=sum(a<0 for a,b in pins);pinnedHH=len(pins)-pinnedF-pinnedR
    q=m.new_int_var(0,13,'');m.add(q==pinnedF+sum(F));m.add(q==pinnedR+sum(R));score=m.new_int_var(0,100,'');m.add(score==pinnedHH+sum(hh)+q);m.maximize(score)
    missingO={a:m.new_bool_var('')for a in out};missingI={b:m.new_bool_var('')for b in inc}
    for a,v in missingO.items():m.add_exactly_one(byO[a]+[v]);routes.append((out[a],0,v))
    for b,v in missingI.items():m.add_exactly_one(byI[b]+[v]);routes.append((0,inc[b],v))
    m.add(missingI[143]==1);nodes=set(out.values())|set(inc.values())
    routes.extend((c,0,1)for c in nodes-set(out.values()));routes.extend((0,c,1)for c in nodes-set(inc.values()));m.add_multiple_circuit(routes)
    proposed=suggested-pins
    for e,v in choices.items():m.add_hint(v,e in proposed)
    seenO={a for a,b in proposed};seenI={b for a,b in proposed}
    for a,v in missingO.items():m.add_hint(v,a not in seenO)
    for b,v in missingI.items():m.add_hint(v,b not in seenI)
    solver=cp_model.CpSolver();solver.parameters.num_search_workers=1;solver.parameters.max_time_in_seconds=seconds;solver.parameters.random_seed=seed
    status=solver.solve(m)
    if status not in {cp_model.FEASIBLE,cp_model.OPTIMAL}:return None
    es=sorted(pins|{e for e,v in choices.items()if solver.value(v)});vscore=round(solver.objective_value);cap=prefix+primary[center]+es
    missing_out=sorted({x for x in O if x>=0}-{x for x,y in primary[center]+es});missing_in=sorted({y for y in I if y>=0}-{y for x,y in primary[center]+es})
    assert not pole_table(cap) and not cycle_sets(bulk+cap) and len(missing_out)==len(missing_in)==101-vscore
    result={'score':vscore,'center':center,'direct_edges':es,'forward':sum(b<0 for a,b in es),'high_high':sum(min(e)>=0 for e in es),'missing_out':missing_out,'missing_in':missing_in,'cycle_sizes':[]}
    if vscore==100:
        assert missing_in==[143] and missing_out!=missing_in
        (Path(__file__).parent/'upper-candidate.json').write_text(json.dumps({'C':C,'source':143,'sink':missing_out[0],'edges':cap})+'\n')
    return result


def driver(args):
    from direct_long import poles
    rng=random.Random(args.seed);data=prepare(True);all_edges=data[6];O,I=data[3:5];best=json.loads(args.hint.read_text());walk=best;args.output.write_text(json.dumps(best)+'\n');diags=defaultdict(int);start=time.monotonic();step=0
    while time.monotonic()-start<args.seconds and best['score']<100:
        step+=1
        if step%5==1:walk=best
        before={tuple(e)for e in walk['direct_edges']};center=walk['center'];primary=data[5][center];usedO={a for a,b in list(before)+primary};usedI={b for a,b in list(before)+primary};front=[e for e in all_edges if e[0]not in usedO and e[1]not in usedI]
        force=rng.choice(front)if front and step%4!=0 else None
        changed=set() if force is None else {s for s,w in poles(force)};free=[e for e in before if not any(s in changed for s,w in poles(e))];rate=rng.choice([.24,.35,.48,.58,.68]);pins={e for e in free if rng.random()<rate}
        right=solve(data,center,pins,before,force,args.subseconds,args.seed+step)
        if right is None:diags['no_model']+=1;continue
        diags['integer']+=1
        if right['score']>best['score']:
            best=right;args.output.write_text(json.dumps(best)+'\n');print('improved',best['score'],'q',best['forward'],'step',step,flush=True)
        if right['score']>=walk['score']-2:walk=right
    print('final',best['score'],step,dict(diags),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--hint',required=True,type=Path);p.add_argument('--output',required=True,type=Path);p.add_argument('--seconds',type=int,default=200);p.add_argument('--subseconds',type=float,default=3);p.add_argument('--seed',type=int,default=938);driver(p.parse_args())
