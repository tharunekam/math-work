"""Retain an exactly neutral ordinary HH fragment and solve only its remaining arm packing."""
import argparse,hashlib,json,sys
from collections import defaultdict
from pathlib import Path
from paired_audit import acyclic,context,group
from reciprocal_obstruction import is_zero_function
from reconstruct_general import residues,verified_cap

HERE=Path(__file__).parent
sys.path.insert(0,str(HERE.parent/'search/solver-deps'))
from ortools.sat.python import cp_model

def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--seconds',type=int,default=30);a=p.parse_args()
    raw=a.input.read_bytes();w=json.loads(raw);hh=list(map(tuple,w['hh_edges']));assert not residues(hh)
    prefix,tail,_,_,_,_,_,_=context();graph=prefix+tail+hh;assert acyclic(graph);A={x for x,y in graph};B={y for x,y in graph}
    pred={y:x for x,y in graph}
    def rep(x):
        while x in pred:x=pred[x]
        return x
    options=[]
    def admit(kind,es,direction=None):
        if not all(x not in A and y not in B and y!=143 for x,y in es):return
        if not acyclic(graph+es):return
        options.append((kind,direction,es))
    for f in (True,False):
        for k in range(1,20):
            for u in range(3*k,187-3*k):
                if f and k==1 and not u%2:continue
                admit('primary' if f and k==1 else 'ordinary_arm',group(u,k,f),f)
    for name,kind in [('C181-refined-single-arms.json','refined_arm'),('C181-joint-rows.json','joint'),('C181-joint-distinct-1HH.json','joint'),('C181-joint-novel-six.json','joint')]:
        for r in json.loads((HERE/name).read_bytes()):admit(kind,list(map(tuple,r['edges'])),r.get('forward'))
    model=cp_model.CpModel();flag=[model.new_bool_var('') for r in options];by=defaultdict(list);groups=defaultdict(list);vertices=set()
    for i,(kind,f,es) in enumerate(options):
        groups[kind,f].append(flag[i])
        for x,y in es:
            by['out',x].append(flag[i]);by['in',y].append(flag[i]);vertices.update([rep(x),rep(y)])
    for flags in by.values():model.add_at_most_one(flags)
    rank={v:model.new_int_var(0,len(vertices)-1,'') for v in vertices}
    for i,(kind,f,es) in enumerate(options):
        for x,y in es:model.add(rank[rep(x)]<rank[rep(y)]).only_enforce_if(flag[i])
    model.add_exactly_one(groups['primary',True])
    model.add(sum(groups['ordinary_arm',True]+groups['refined_arm',True])==sum(groups['ordinary_arm',False]+groups['refined_arm',False]))
    score=len(hh)+sum((sum(x>=0 for x,y in es)-(3 if kind=='primary' else 0))*flag[i] for i,(kind,f,es) in enumerate(options))
    model.add(score<=100);model.maximize(score)
    solver=cp_model.CpSolver();solver.parameters.num_search_workers=1;solver.parameters.max_time_in_seconds=a.seconds
    status=solver.solve(model)
    out={'input_sha256':hashlib.sha256(raw).hexdigest(),'fixed_HH':len(hh),'available':{str(k):len(v) for k,v in groups.items()},
         'status':solver.status_name(status),'bound':solver.best_objective_bound,'seconds':solver.wall_time}
    if status in [cp_model.OPTIMAL,cp_model.FEASIBLE]:
        sr=[options[i] for i,f in enumerate(flag) if solver.value(f)]
        cap=prefix+hh+[e for k,f,s in sr for e in s];actual=tail+cap
        assert acyclic(actual) and not residues(cap) and is_zero_function(cap)
        O=set(range(187))-{x for x,y in actual};I=set(range(187))-{y for x,y in actual}
        achieved=101-len(O);assert len(O)==len(I) and 143 in I and achieved==solver.value(score)
        out.update(score=achieved,remaining_out=sorted(O),remaining_in=sorted(I),rows=sr,hh_edges=hh,edges=cap,
                   complete_upper_cap=achieved==100)
        if achieved==100:
            sink,=O;source,=I;assert verified_cap(181,cap,source,sink);out.update(sink=sink,source=source,C=181)
    a.output.write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k not in ['rows','hh_edges','edges','remaining_out','remaining_in']})
if __name__=='__main__':main()
