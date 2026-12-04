"""Optimize simultaneous elementary HH jump replacements around the exact 89-score fragment."""
import argparse,hashlib,json,sys
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from paired_audit import context,group,acyclic
from reconstruct_general import residues,verified_cap
from reciprocal_obstruction import is_zero_function
from joint_rows_v2 import hh,jump_choices
HERE=Path(__file__).parent
sys.path.insert(0,str(HERE.parent/'search/solver-deps'))
from ortools.sat.python import cp_model
def main():
    p=argparse.ArgumentParser();p.add_argument('witness',type=Path);p.add_argument('out',type=Path);arg=p.parse_args();raw=arg.witness.read_bytes();r=json.loads(raw)
    fixed,tail,*_=context();arm=[e for row in [(r['center'],1,True)]+list(map(tuple,r['optional_rows'])) for e in group(*row)]
    base=fixed+tail+arm;pred={y:x for x,y in base};A={x for x,y in base};B=set(pred)
    def rep(x):
        while x in pred:x=pred[x]
        return x
    h0=list(map(tuple,r['hh_edges']));opts=[]
    for i,(a,b) in enumerate(h0):
        opts.append((i,[(a,b)]))
        if (a+b)%2:continue
        for ds in jump_choices(Q(1,b-a),2):
            es=[hh((a+b)//2,d) for d in ds]
            if all(0<=v<=186 for e in es for v in e) and all(x not in A and y not in B and y!=143 for x,y in es) and acyclic(base+es):opts.append((i,es))
    model=cp_model.CpModel();by=defaultdict(list);indices=defaultdict(list);vv={rep(v) for i,es in opts for e in es for v in e}
    rank={v:model.new_int_var(0,len(vv)-1,'') for v in vv};flags=[]
    for i,es in opts:
        flag=model.new_bool_var('');flags.append(flag);indices[i].append(flag);model.add_hint(flag,len(es)==1)
        for x,y in es:
            by[0,x].append(flag);by[1,y].append(flag);model.add(rank[rep(x)]<rank[rep(y)]).only_enforce_if(flag)
    for f in by.values():model.add_at_most_one(f)
    for f in indices.values():model.add_exactly_one(f)
    score=r['score']+sum(v for v,(i,es) in zip(flags,opts) if len(es)>1)
    model.add(score<=100);model.maximize(score);s=cp_model.CpSolver();s.parameters.max_time_in_seconds=15;s.parameters.num_search_workers=1;status=s.solve(model);out={'status':s.status_name(status),'choices':len(opts),'bound':s.best_objective_bound,'source_sha256':hashlib.sha256(raw).hexdigest()}
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        chosen=[e for (i,es),v in zip(opts,flags) if s.value(v) for e in es];cap=fixed+arm+chosen;gr=cap+tail
        assert acyclic(gr) and not residues(cap) and is_zero_function(cap)
        oo=set(range(187))-{x for x,y in gr};ii=set(range(187))-{y for x,y in gr};assert 101-len(oo)==s.value(score) and len(oo)==len(ii) and 143 in ii
        out.update(score=s.value(score),hh_edges=chosen,center=r['center'],optional_rows=r['optional_rows'],remaining_out=sorted(oo),remaining_in=sorted(ii))
        if s.value(score)==100:
            sink,=oo;assert verified_cap(181,cap,143,sink);out.update(edges=cap,source=143,sink=sink,C=181)
    arg.out.write_text(json.dumps(out,indent=2)+'\n');print('choices',len(opts),'status',s.status_name(status),'bound',s.best_objective_bound,'score',out.get('score'))
if __name__=='__main__':main()
