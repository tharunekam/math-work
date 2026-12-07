"""Exact CP-SAT geometric search on the eleven unresolved prescribed residuals."""
import argparse,json
from pathlib import Path
from ortools.sat.python import cp_model

def allowed_origins(side,labels,skip):
    # A horizontal line through a placed tile cuts distinct tiles to its left
    # and right. Compute both lengths with disjoint source tiles, allowing
    # either orientation for each unseen tile. The same test applies vertically.
    lim=(1<<(side+1))-1
    dp=[0]*(side+1);dp[0]=1
    for k in labels:
        if k==skip:continue
        nxt=dp.copy()
        for l,rights in enumerate(dp):
            if not rights:continue
            nxt[l]|=((rights<<k)|(rights<<(k+1)))&lim
            for d in (k,k+1):
                if l+d<=side:nxt[l+d]|=rights
        dp=nxt
    return {w:[l for l in range(side-w+1) if dp[l]>>(side-l-w)&1] for w in (skip,skip+1)}

def solve(side,labels,seconds,workers):
    m=cp_model.CpModel();coords=[];X=[];Y=[];W=[];H=[]
    for k in labels:
        rotated=m.new_bool_var(f'rot{k}')
        x=m.new_int_var(0,side-k,f'x{k}');y=m.new_int_var(0,side-k,f'y{k}')
        w=m.new_int_var(k,k+1,f'w{k}');h=m.new_int_var(k,k+1,f'h{k}')
        m.add(w==k+rotated);m.add(h==k+1-rotated)
        ex=m.new_int_var(k,side,f'ex{k}');ey=m.new_int_var(k,side,f'ey{k}')
        X.append(m.new_interval_var(x,w,ex,f'ix{k}'));Y.append(m.new_interval_var(y,h,ey,f'iy{k}'))
        W.append(w);H.append(h)
        ds=allowed_origins(side,labels,k)
        tx=[(pos,b) for b in (0,1) for pos in ds[k+b]]
        ty=[(pos,b) for b in (0,1) for pos in ds[k+1-b]]
        if not tx or not ty:return 'INFEASIBLE_PROJECTION',None,{}
        m.add_allowed_assignments([x,rotated],tx)
        m.add_allowed_assignments([y,rotated],ty)
        coords.append((k,x,y,w,h,ex,ey,rotated))
    m.add_no_overlap_2d(X,Y);m.add_cumulative(X,H,side);m.add_cumulative(Y,W,side)
    k,x,y,w,h,_,_,b=coords[-1]
    m.add(b==0);m.add(2*x+w<=side);m.add(2*y+h<=side)
    for axis in (0,1):
        for cut in sorted({0,side-1,side//4,side//2,(3*side)//4}):
            terms=[]
            for k,x,y,w,h,ex,ey,b in coords:
                origin,end,extra=(y,ey,b) if axis==0 else (x,ex,b.Not())
                before=m.new_bool_var(f'pre{axis}_{cut}_{k}')
                hit=m.new_bool_var(f'hit{axis}_{cut}_{k}')
                after=m.new_bool_var(f'post{axis}_{cut}_{k}')
                m.add_exactly_one([before,hit,after])
                m.add(end<=cut).only_enforce_if(before);m.add(origin>=cut+1).only_enforce_if(after)
                m.add(origin<=cut).only_enforce_if(hit);m.add(end>=cut+1).only_enforce_if(hit)
                wide=m.new_bool_var(f'extra{axis}_{cut}_{k}')
                m.add_bool_and([hit,extra]).only_enforce_if(wide)
                m.add_bool_or([hit.Not(),extra.Not(),wide])
                terms.extend([k*hit,wide])
            m.add(sum(terms)==side)
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=workers;solver.parameters.random_seed=20261205
    solver.parameters.use_energetic_reasoning_in_no_overlap_2d=True
    solver.parameters.use_timetabling_in_no_overlap_2d=True
    st=solver.solve(m);name=solver.status_name(st)
    stats={'wall_time':solver.wall_time,'branches':solver.num_branches,'conflicts':solver.num_conflicts}
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return name,None,stats
    return name,[(k,solver.value(x),solver.value(y),solver.value(w),solver.value(h)) for k,x,y,w,h,*_ in coords],stats

def validate(side,tiles):
    if sum(w*h for k,x,y,w,h in tiles)!=side*side:raise ValueError('wrong area')
    for i,(k,x,y,w,h) in enumerate(tiles):
        if sorted((w,h))!=[k,k+1] or min(x,y)<0 or x+w>side or y+h>side:raise ValueError('invalid tile')
        for _,X,Y,W,H in tiles[:i]:
            if not (x+w<=X or X+W<=x or y+h<=Y or Y+H<=y):raise ValueError('overlap')

def main():
    p=argparse.ArgumentParser();p.add_argument('solver');p.add_argument('--shard',type=int,required=True)
    p.add_argument('--count',type=int,default=4);p.add_argument('--seconds',type=int,default=240);p.add_argument('--workers',type=int,default=2)
    a=p.parse_args();source=Path(__file__).with_name('residual-and-network-results.json')
    st,fixture,_=solve(16,[2,3,4,5,6,7,9],10,1)
    if not fixture:raise RuntimeError(f'Known feasible 16-square returned {st}')
    validate(16,fixture)
    print(json.dumps({'validation':'seven distinct oblongs in a 16-square','status':st}),flush=True)
    rows=[q for r in json.loads(source.read_text())['residual_geometry']['results'] for q in r['cases'] if q['status']=='UNKNOWN']
    for i,r in enumerate(rows):
        if i%a.count!=a.shard:continue
        labels=sorted(r['residual']);s=r['residual_side'];assert sum(k*(k+1) for k in labels)==s*s
        status,tiles,stats=solve(s,labels,a.seconds,a.workers)
        event={'case':i,'n':r['n'],'side':s,'labels':labels,'status':status,'stats':stats}
        if tiles:
            from balance import build_pool
            from complements import load_catalog
            validate(s,tiles)
            pool=build_pool(a.solver,96,load_catalog())
            masks={sum(1<<(k-1) for k in labs):(side,g) for (parent,side,labs),g in pool.items() if not parent and len(set(labs))==len(labs)}
            boards=[(s,tiles),*(masks[int(k)] for k in r['anchors'])]
            for size,g in boards:validate(size,g)
            assert sorted(b[0] for _,g in boards for b in g)==list(range(1,r['n']+1))
            event['squares']=boards
        print(json.dumps(event),flush=True)
        if tiles:break

if __name__=='__main__':main()
