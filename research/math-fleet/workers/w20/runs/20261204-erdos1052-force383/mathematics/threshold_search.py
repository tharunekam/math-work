"""Propose certified minimum thresholds. Python is a producer, not a checker.

For a state with counterexample support of minimum r, either r<T and its
ordinary certified child satisfies child.lower<=T, or the same support is a
witness with its lower limit raised to T. A checked cap at (tokens,v,T) then
discharges the second alternative, eliminating all larger children together.
"""
from collections import Counter
from pathlib import Path
import hashlib,json,sys,time
import singleton_half_search as sh

def run(label):
    start=time.monotonic();stats=sh.Stats(); shape=Counter();ops=[]
    def walk(state,depth):
        ps,v,N=state;num,den=sh.ratio(state)
        shape['max_depth']=max(shape['max_depth'],depth)
        if sh.singleton_half(state,num,den):
            ops.append(0);shape['leaves']+=1;return
        kids,reason=sh.children(state,num,den,stats)
        assert reason is None,reason
        shape['original_arity_total']+=len(kids)
        # The threshold may be any candidate. We explicitly retest the cap at
        # that selected value, so no monotonicity assumption is used.
        cut=next((r for r,_ in sorted(kids) if r>N and
                  sh.singleton_half((ps,v,r),num,den)),None)
        if cut is not None:
            surviving=[k for k in kids if k[0]<cut]
            # Replacing one ordinary child leaf by an equal number of cap checks
            # is often still profitable: the old parent need not erase a token.
            ops.extend([2+len(surviving),cut]);shape['cut_branches']+=1
            shape['tail_children_avoided']+=len(kids)-len(surviving)
            shape['threshold_caps']+=1;kids=surviving
        else:ops.extend([2+len(kids),0]);shape['ordinary_branches']+=1
        shape['empty_after_cut']+=not kids
        for _,child in kids:walk(child,depth+1)
    walk(sh.ROOTS[label][1],0);shape['nodes']=shape['leaves']+shape['cut_branches']+shape['ordinary_branches']
    return {'root':label,'shape':dict(shape),'seconds':round(time.monotonic()-start,3),
      'bounds':'singleton-half global minimum; exact supplied threshold cap',
      'input':'original two canonical roots','official_checked':False},ops
if __name__=='__main__':
    dest=Path(__file__).resolve().parent/'threshold-search';dest.mkdir(exist_ok=True)
    rows=[]
    for name in sh.ROOTS:
        r,ops=run(name);raw=json.dumps(ops,separators=(',',':')).encode()
        r.update(opcode_count=len(ops),opcode_bytes=len(raw),opcode_sha256=hashlib.sha256(raw).hexdigest())
        (dest/(name+'.ops.json')).write_bytes(raw);rows.append(r);print(json.dumps(r),flush=True)
    (dest/'audit.json').write_text(json.dumps(rows,indent=2)+'\n')
