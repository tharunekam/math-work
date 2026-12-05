"""Replay the nine unresolved mixed-label anchor complements from root desk note 1114138."""
import argparse,json,subprocess
from ortools.sat.python import cp_model
from residual_cpsat import allowed_origins,validate

ANCHORS=[132172183208962, 193715722701828, 202668645777926, 222236861556770, 222304507291666, 237852949316107, 237853012230663, 275428063382588, 275428331776012]
def events(side,labels,seconds,workers,geometric=True,hints=None):
    model=cp_model.CpModel()
    rotations=[model.new_bool_var(f'rot{k}') for k in labels]
    all_axes=[];intervals=[]
    for axis in (0,1):
        balance=[[] for _ in range(side+1)]; starts=[];axis_intervals=[]
        for i,k in enumerate(labels):
            allowed=allowed_origins(side,labels,k);literals=[];positions=[];rotated=[]
            for b in (0,1):
                along=k+(b if axis==0 else 1-b)
                cross=2*k+1-along
                for p in allowed[along]:
                    lit=model.new_bool_var(f'z{axis}_{i}_{b}_{p}')
                    literals.append(lit);positions.append(p*lit)
                    if b:rotated.append(lit)
                    balance[p].append(cross*lit);balance[p+along].append(-cross*lit)
            if not literals:return 'INFEASIBLE_PROJECTION',None
            model.add_exactly_one(literals);model.add(sum(rotated)==rotations[i])
            pos=model.new_int_var(0,side-k,f'p{axis}_{i}');model.add(pos==sum(positions));starts.append(pos)
            length=k+(rotations[i] if axis==0 else 1-rotations[i])
            end=model.new_int_var(k,side,f'e{axis}_{i}')
            axis_intervals.append(model.new_interval_var(pos,length,end,f'I{axis}_{i}'))
            if hints:
                model.add_hint(pos,hints[i][axis+1])
        for u,terms in enumerate(balance):
            model.add(sum(terms)==(side if u==0 else -side if u==side else 0))
        all_axes.append(starts);intervals.append(axis_intervals)
    x,y=all_axes
    model.add(rotations[-1]==0)
    model.add(2*x[-1]+labels[-1]<=side);model.add(2*y[-1]+labels[-1]+1<=side)
    if geometric:model.add_no_overlap_2d(*intervals)
    if hints:
        for i,k in enumerate(labels):model.add_hint(rotations[i],int(hints[i][3]==k+1))
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=seconds;solver.parameters.num_search_workers=workers
    solver.parameters.random_seed=314229;solver.parameters.linearization_level=2
    st=solver.solve(model);name=solver.status_name(st)
    if st not in (cp_model.FEASIBLE,cp_model.OPTIMAL):return name,None
    boxes=[(k,solver.value(x[i]),solver.value(y[i]),k+solver.value(rotations[i]),k+1-solver.value(rotations[i])) for i,k in enumerate(labels)]
    # Project the candidate again outside CP-SAT. Projection feasibility
    # alone permits intersecting tiles; only a geometry solution is a packing.
    for u in range(side):
        assert sum(h for _,x,y,w,h in boxes if x<=u<x+w)==side
        assert sum(w for _,x,y,w,h in boxes if y<=u<y+h)==side
    if geometric:validate(side,boxes)
    return name,boxes

def main():
    p=argparse.ArgumentParser();p.add_argument('solver');p.add_argument('--shard',type=int,required=True)
    p.add_argument('--shards',type=int,default=3);p.add_argument('--seconds',type=int,default=200)
    a=p.parse_args();st,fixture=events(16,[2,3,4,5,6,7,9],12,1)
    if not fixture:raise RuntimeError(f'Positive 16-square fixture failed: {st}')
    validate(16,fixture);print(json.dumps({'fixture':st}),flush=True)
    for i,anchor in enumerate(ANCHORS):
        if i%a.shards!=a.shard:continue
        first=[k for k in range(1,49) if anchor>>(k-1)&1]
        second=[k for k in range(1,49) if k not in first]
        assert sum(k*(k+1) for k in first)==sum(k*(k+1) for k in second)==140**2
        ps,hint=events(140,second,min(55,a.seconds),2,False)
        row={'index':i,'n':48,'anchor':str(anchor),'complement':second,'projection':ps}
        if ps not in ('INFEASIBLE','INFEASIBLE_PROJECTION'):
            fs,boxes=events(140,second,a.seconds,2,True,hint);row['geometry']=fs
            if boxes:
                row['verified_complement']=boxes
                out=subprocess.check_output([a.solver,'140','10000000',*map(str,first)],text=True).splitlines()
                name,nodes=out[0].split();row['anchor_replay']=[name,int(nodes)]
                if name=='WITNESS':
                    other=[tuple(map(int,l.split())) for l in out[1:]];validate(140,other)
                else:
                    ast,other=events(140,first,300,2);row['anchor_event_replay']=ast
                if other:
                    validate(140,other);assert sorted(p[0] for p in other+boxes)==list(range(1,49))
                    row['squares']=[(140,other),(140,boxes)]
        print(json.dumps(row),flush=True)
        if 'squares' in row:return

if __name__=='__main__':main()
