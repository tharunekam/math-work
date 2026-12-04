"""Exact exploratory pruning using the compulsory terminal of each branch.

Given actual minimum r, its odd cost is paid before pricing the other
terminals.  Unlike erasing r from the support, erasing r from the terminal
product does not add r to the remaining cost budget.
"""
from collections import Counter
from pathlib import Path
import json,time
import singleton_half_search as sh
from audit_linear_caps import S,cd,bound_product,pure,price,prime_floor

def rest_bound(ps,N):
    m=min(ps,default=1)
    weights=[max(price(prime_floor(q,N)),S+cd(S,max(N,2*q*m-1)-1)) for q in ps]
    return cd(bound_product(weights)*pure(N),S)

def run(label,tail=True):
    start=time.monotonic();stats=sh.Stats();shape=Counter();ops=[]
    def visit(state,depth):
        ps,v,N=state;n,d=sh.ratio(state);shape['max_depth']=max(shape['max_depth'],depth)
        if sh.singleton_half(state,n,d):
            ops.append(0);shape['linear_leaves']+=1;return
        kids,reason=sh.children(state,n,d,stats);assert reason is None,reason
        shape['candidate_count']+=len(kids);threshold=0
        if tail:
            threshold=next((r for r,_ in sorted(kids) if r>N and
                sh.singleton_half((ps,v,r),n,d)),0)
        survivors=[];rejects=0;mask=0
        for j,(r,child) in enumerate(kids):
            if threshold and r>=threshold:shape['skipped_by_tail']+=1;continue
            rest=child[0][1:]
            bound=cd(price(r)*rest_bound(rest,r+1),S)
            if bound*d < S*n:
                shape['excluded_by_min_charge']+=1;mask|=1<<j;rejects+=1
            else:survivors.append((r,child))
        shape['branches']+=1;shape['tail_caps']+=bool(threshold);shape['min_charge_rows']+=rejects
        shape['empty_after_filters']+=not survivors
        ops.extend((2+len(survivors),threshold,mask))
        for _,child in survivors:visit(child,depth+1)
    visit(sh.ROOTS[label][1],0)
    shape['nodes']=shape['branches']+shape['linear_leaves']
    return dict(mode='tail+minimum' if tail else 'minimum',root=label,counts=dict(shape),
       elapsed=round(time.monotonic()-start,3),official_checked=False),ops
if __name__=='__main__':
    root=Path(__file__).resolve().parent/'threshold-search';root.mkdir(exist_ok=True);rows=[]
    for tail in [False,True]:
        for label in sh.ROOTS:
            row,ops=run(label,tail);rows.append(row);print(json.dumps(row),flush=True)
    (root/'minimum-charge-audit.json').write_text(json.dumps(rows,indent=2)+'\n')
