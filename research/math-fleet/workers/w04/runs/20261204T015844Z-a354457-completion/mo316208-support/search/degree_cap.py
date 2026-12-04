"""Match a floating-sink C181 cap with an independently checked coupled two-long-edge row."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
from direct_cap import BRIDGES,add_neutrality,restrict_group,cp_model
from prime_channel import strengthen
from three_bridge import pole_table
from translated_sat import cycle_sets
from wide_extension import input_data,midpoint_candidates


def neutral_group(center,k,forward):
    edges=[(center,-2*k),(center+3*k,center+k),(center-3*k,center-k)]
    return edges if forward else [(b,a) for a,b in edges]


def geometry(float_sink=False,float_source=False):
    width,seed,bulk,initial_out,initial_in=input_data(104)
    prefix=seed+BRIDGES['f82r87f9'][:6]
    fixed=bulk+prefix
    occupied_out={a for a,b in fixed}
    occupied_in={b for a,b in fixed}
    high_out=set(initial_out)-occupied_out
    high_in=set(initial_in)-occupied_in
    low_pool={-2*k for k in range(1,20)}
    low_out=low_pool-occupied_out
    low_in=low_pool-occupied_in
    open_out=high_out|low_out
    open_in=high_in|low_in
    parent={}
    def root(x):
        if x not in parent:parent[x]=x
        if parent[x]!=x:parent[x]=root(parent[x])
        return parent[x]
    for a,b in fixed:
        x,y=root(a),root(b)
        assert x!=y
        parent[x]=y
    reps=sorted({root(v) for v in open_out|open_in})
    numbering={x:i+1 for i,x in enumerate(reps)}
    outs={v:numbering[root(v)] for v in open_out}
    ins={v:numbering[root(v)] for v in open_in}
    assert len(set(outs.values()))==len(outs) and len(set(ins.values()))==len(ins)
    candidates={}
    for center in sorted(high_out|high_in):
        for k in range(1,20):
            if center<3*k:continue
            for forward in (True,False):
                mandatory=forward and k==1
                if mandatory and center%2==0:continue
                edges=neutral_group(center,k,forward)
                if any(a not in outs or b not in ins or (a==131 and not float_sink) or (b==143 and not float_source) for a,b in edges):continue
                if cycle_sets(fixed+edges):continue
                assert not pole_table(edges)
                candidates[center,k,forward]=edges
    return width,prefix,bulk,outs,ins,candidates


def run(args):
    width,prefix,bulk,outs,ins,rows=geometry(args.float_sink,args.float_source)
    model=cp_model.CpModel()
    by_out=defaultdict(list);by_in=defaultdict(list);routes=defaultdict(list)
    def use_edge(a,b,flag):
        by_out[a].append(flag);by_in[b].append(flag);routes[outs[a],ins[b]].append(flag)
    selectors={key:model.new_bool_var('')for key in rows}
    mandatory=[];forward=[];reverse=[]
    for (u,k,f),edges in rows.items():
        flag=selectors[u,k,f]
        if f and k==1:mandatory.append(flag)
        elif f:forward.append(flag)
        else:reverse.append(flag)
        for a,b in edges:use_edge(a,b,flag)
    assert (len(mandatory),len(forward),len(reverse))==(40,402+6*args.float_sink,530+args.float_source)
    model.add_exactly_one(mandatory)
    coupled_edges={};coupled={};coupled_delta={};coupled_weight={}
    for idx,record in enumerate(json.loads(args.joint.read_text())):
        es=[tuple(e) for e in record['edges']]
        if any(a not in outs or b not in ins or (a==131 and not args.float_sink) or (b==143 and not args.float_source) for a,b in es):continue
        weight=len(es)-1
        assert len({a for a,b in es if a>=0})==len({b for a,b in es if b>=0})==weight
        assert len({a for a,b in es if a<0})==len({b for a,b in es if b<0})==1
        coupled_weight[idx]=weight
        assert not pole_table(es) and not cycle_sets(bulk+prefix+es)
        flag=model.new_bool_var('joint');coupled[idx]=flag;coupled_edges[idx]=es
        coupled_delta[idx]=sum(a%2 for a,b in es if a>=0)-sum(b%2 for a,b in es if b>=0)
        assert coupled_delta[idx]==record['odd_high_out_minus_in']
        model.add(flag<=sum(selectors[u,1,True] for u in record['compatible_mandatory_centers']))
        for a,b in es:use_edge(a,b,flag)
    n_joint=sum(coupled.values())
    model.add(n_joint>=args.min_joint)
    model.add(n_joint<=args.max_pairs)
    pairs=model.new_int_var(0,args.max_pairs,'separate_pairs')
    total_pairs=model.new_int_var(args.min_pairs,args.max_pairs,'all_pairs');model.add(total_pairs==pairs+n_joint)
    model.add(sum(forward)==pairs);model.add(sum(reverse)==pairs)
    high_out=sorted(v for v in outs if v>=0);high_in=sorted(v for v in ins if v>=0)
    ordinary={}
    if args.tiles:
        cover=defaultdict(list)
        for raw in json.loads(args.tiles.read_text()):
            tile=[tuple(e) for e in raw]
            if any(a not in outs or b not in ins or (a==131 and not args.float_sink) or (b==143 and not args.float_source) for a,b in tile):continue
            if cycle_sets(bulk+prefix+tile):continue
            flag=model.new_bool_var('')
            for edge in tile:cover[edge].append(flag)
        for (a,b),flags in cover.items():
            flag=model.new_bool_var('');model.add(sum(flags)==flag)
            ordinary[a,b]=flag;use_edge(a,b,flag)
    else:
        groups,_=midpoint_candidates(high_out,high_in)
        pool={tuple(e) for e in json.loads(args.pool.read_text())} if args.pool else None
        for _,raw in sorted(groups.items()):
            local=[e for e in raw if outs[e[0]]!=ins[e[1]] and (args.float_sink or e[0]!=131) and (args.float_source or e[1]!=143)]
            if pool is not None:local=[e for e in local if e in pool]
            weights,scale=restrict_group(local)
            if not weights:continue
            terms=[]
            for (a,b),w in weights.items():
                flag=model.new_bool_var('');ordinary[a,b]=flag;terms.append((flag,w));use_edge(a,b,flag)
                if (b,a)in ordinary:model.add_at_most_one(flag,ordinary[b,a])
            add_neutrality(model,terms,scale)
            if args.primes:strengthen(model,weights,scale,ordinary)
    digon_slots={v:model.new_bool_var('digon') for v in set(high_out)&set(high_in) if args.digons}
    for vertex,flag in digon_slots.items():by_out[vertex].append(flag);by_in[vertex].append(flag)
    if digon_slots:model.add(sum(digon_slots.values())==2*model.new_int_var(0,len(digon_slots)//2,'count_digons'))
    omissions_out={v:model.new_bool_var('')for v in outs}
    omissions_in={v:model.new_bool_var('')for v in ins}
    for v,flag in omissions_out.items():
        model.add_exactly_one([*by_out[v],flag]);routes[outs[v],0].append(flag)
    for v,flag in omissions_in.items():
        model.add_exactly_one([*by_in[v],flag]);routes[0,ins[v]].append(flag)
    if not args.float_sink:model.add(omissions_out[131]==1)
    if not args.float_source:model.add(omissions_in[143]==1)
    nodes=set(outs.values())|set(ins.values())
    for c in nodes-set(outs.values()):routes[c,0].append(1)
    for c in nodes-set(ins.values()):routes[0,c].append(1)
    final_routes=[]
    for (a,b),flags in routes.items():
        if len(flags)==1:selector=flags[0]
        else:selector=model.new_bool_var('');model.add(selector==sum(flags))
        final_routes.append((a,b,selector))
    # The reported graph is always checked for actual cycles after solving.
    # The base high-odd OUT surplus is one. An F or R row removes respectively
    # +1 or -1 if its center is odd. Ordinary HH conservation then gives mod 4.
    baseline=sum(v%2 for v in high_out)-sum(v%2 for v in high_in)
    row_surplus=sum((1 if f else -1)*flag for (u,k,f),flag in selectors.items()if u%2)
    row_surplus+=sum(coupled_delta[i]*flag for i,flag in coupled.items())
    omitted=sum(omissions_out[v] for v in high_out if v%2)-sum(omissions_in[v] for v in high_in if v%2)
    model.add(baseline-row_surplus-omitted==4*model.new_int_var(-40,40,''))
    score=model.new_int_var(0,100,'filled_slots');model.add(score==sum(ordinary.values())+sum(digon_slots.values())+5*pairs+sum(coupled_weight[i]*flag for i,flag in coupled.items()))
    full=model.new_bool_var('full');model.add(score==100).only_enforce_if(full);model.add(score<100).only_enforce_if(full.Not())
    for vertex in set(high_out)&set(high_in):model.add(omissions_out[vertex]+omissions_in[vertex]<=1).only_enforce_if(full)
    if args.full:model.add(score==100)
    else:model.maximize(score)
    if args.pins:
        locked=json.loads(args.pins.read_text())
        for key in locked['rows']:model.add(selectors[tuple(key)]==1)
        for edge in locked['edges']:model.add(ordinary[tuple(edge)]==1)
    if args.hint:
        hint=json.loads(args.hint.read_text());u=hint.get('center',9)
        for extra_flag in digon_slots.values():model.add_hint(extra_flag,0)
        chosen={tuple(e)for e in hint['hh_edges']};chosen_rows={(u,1,True)}|{tuple(r) for r in hint.get('optional_rows',[])}
        assert chosen<=ordinary.keys() and chosen_rows<=selectors.keys()
        for key,flag in selectors.items():model.add_hint(flag,key in chosen_rows)
        for e,flag in ordinary.items():model.add_hint(flag,e in chosen)
        hinted_joint=set(hint.get('joint_ids',[]))
        for idx,flag in coupled.items():model.add_hint(flag,idx in hinted_joint)
        filled=chosen|{e for key in chosen_rows for e in rows[key]}|{e for idx in hinted_joint for e in coupled_edges[idx]}
        used_out={a for a,b in filled};used_in={b for a,b in filled}
        for v,flag in omissions_out.items():model.add_hint(flag,v not in used_out)
        for v,flag in omissions_in.items():model.add_hint(flag,v not in used_in)
        pair_count=(len(chosen_rows)-1)//2;model.add_hint(pairs,pair_count);model.add_hint(total_pairs,pair_count+len(hinted_joint));model.add_hint(score,len(chosen)+5*pair_count+sum(coupled_weight[i]for i in hinted_joint))
    assert not model.validate(),model.validate()
    report={'C':width,'mandatory_centers':len(mandatory),'optional_forward':len(forward),'optional_reverse':len(reverse),'joint_rows':len(coupled),'min_joint':args.min_joint,'degree_only':True,'digon_pool':bool(digon_slots),'ordinary_arcs':len(ordinary),'components':len(nodes),'max_pairs':args.max_pairs,'source':None if args.float_source else 143,'sink':None if args.float_sink else 131,'threads':args.threads,'seconds':args.seconds,'seed':args.seed,'full_only':args.full,'prime_propagation':args.primes,'ordinary_pool':args.pool.name if args.pool else None,'ordinary_tiles':args.tiles.name if args.tiles else None}
    print(report,flush=True)
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=args.seconds;solver.parameters.num_search_workers=args.threads;solver.parameters.random_seed=args.seed
    class Incumbent(cp_model.CpSolverSolutionCallback):
        def __init__(self):super().__init__();self.best=-1
        def on_solution_callback(self):
            chosen=[e for e,flag in ordinary.items()if self.value(flag)]
            used_rows=[key for key,flag in selectors.items()if self.value(flag)];required=[k for k in used_rows if k[1:]==(1,True)];assert len(required)==1
            extra=[k for k in used_rows if k!=required[0]];q=sum(1 for u,k,f in extra if f);assert q==len(extra)-q and q<=args.max_pairs
            joint_ids=[idx for idx,v in coupled.items() if self.value(v)]
            assert len(joint_ids)>=args.min_joint and args.min_pairs<=q+len(joint_ids)<=args.max_pairs
            joint_es=[e for idx in joint_ids for e in coupled_edges[idx]]
            pool=sorted(v for v,f in digon_slots.items()if self.value(f));assert len(pool)%2==0
            digon_edges=[e for a,b in zip(pool[::2],pool[1::2]) for e in [(a,b),(b,a)]]
            achieved=len(chosen)+len(digon_edges)+5*q+sum(coupled_weight[i]for i in joint_ids)
            if achieved<=self.best:return
            self.best=achieved
            edges=prefix+chosen+joint_es+digon_edges+[edge for key in used_rows for edge in rows[key]]
            assert not pole_table(edges)
            cycles=cycle_sets(bulk+edges)
            selected=[e for k in used_rows for e in rows[k]]+chosen+joint_es+digon_edges
            usedO={a for a,b in selected if a>=0};usedI={b for a,b in selected if b>=0}
            assert len(usedO)==3+achieved and len(usedI)==2+achieved
            payload={'score':achieved,'hh_count':len(chosen),'hh_edges':chosen,'center':required[0][0],'optional_rows':extra,'joint_ids':joint_ids,'joint_edges':joint_es,'digon_edges':digon_edges,'cycle_sizes':[len(c)for c in cycles],'seconds':self.wall_time}
            args.output.with_suffix('.incumbent.json').write_text(json.dumps(payload)+'\n');print('score',achieved,'ordinary',len(chosen),'pairs',q,'joint',joint_ids,'u',required[0][0],flush=True)
            if achieved==100:
                missing_out=set(high_out)-usedO;missing_in=set(high_in)-usedI
                assert len(missing_out)==len(missing_in)==1 and missing_out!=missing_in
                sink=next(iter(missing_out));source=next(iter(missing_in))
                assert (args.float_sink or sink==131) and (args.float_source or source==143)
                (args.output.parent/('upper-candidate.json' if not cycles else args.output.stem+'.cyclic-degree.json')).write_text(json.dumps({'C':width,'edges':edges,'source':source,'sink':sink,'center':required[0][0],'optional_rows':extra,'joint_ids':joint_ids,'joint_edges':joint_es,'cycles':cycles})+'\n')
    callback=Incumbent();status=solver.solve(model,callback);report.update(solver_status=solver.status_name(status),best_score=callback.best,statistics=solver.response_stats());args.output.write_text(json.dumps(report,indent=2)+'\n');print(report['solver_status'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,required=True);p.add_argument('--joint',type=Path,required=True);p.add_argument('--min-joint',type=int,default=1);p.add_argument('--digons',action='store_true');p.add_argument('--max-pairs',type=int,default=4,choices=range(14));p.add_argument('--min-pairs',type=int,default=0);p.add_argument('--pins',type=Path);p.add_argument('--hint',type=Path);p.add_argument('--pool',type=Path);p.add_argument('--tiles',type=Path);p.add_argument('--primes',action='store_true');p.add_argument('--full',action='store_true');p.add_argument('--float-sink',action='store_true');p.add_argument('--float-source',action='store_true');p.add_argument('--seconds',type=int,default=480);p.add_argument('--threads',type=int,default=3);p.add_argument('--seed',type=int,default=211);run(p.parse_args())
