"""Complete a rank-independent global classification from every admissible Pell class."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from math import prod,isqrt
import json,sys
from wide_paired import profile
from wide_gap import run,start_bound
from prescribed_rank import root
from fast_project import fast_records
import pell_fibers,w10_follow
from stream_wide import data_index
from sympy import divisors
from segments import rows
from recover_cover import classes,rank_record
from integral_classes import kernel,mask,integer,necessary

def square_case(abc,z,entry):
    _,D,i,j,_=entry;assert D==1
    a,b=abc[i],abc[j];h,g,k=2*a*b,a+b,b-a;xs=set()
    for u in divisors(k*k):
        v=k*k//u
        if v<u or (u+v)%2:continue
        U=(u+v)//2;x,rem=divmod(U-g,h)
        if rem==0 and x>0:
            N=prod(1+x*c for c in abc);y=isqrt(N)
            if y*y==N:xs.add((x,y))
    return sorted(xs)

def finish(idx):
    file=root/f'wide-paired-{idx}.json'
    if not file.exists():profile(idx,25000)
    rec=json.loads(file.read_bytes());abc=rec['abc'];base=data_index()[idx]
    needs=lambda z: not any(s[1]==1 for s in z['legs']) and len(z['legs'])<2
    if any(needs(z) for z in rec['classes']) and rec['limit']<110000:
        profile(idx,110000);rec=json.loads(file.read_bytes())
    for longfile in root.glob(f'wide-long-class-{idx}-*.json'):
        longdata=json.loads(longfile.read_bytes());j=longdata['class_id'];assert longdata['bound']['squarefree']==rec['classes'][j]['squarefree']
        rec['classes'][j]['legs']=longdata['options'];rec['limit']=max(rec['limit'],longdata['limit'])
        (root/f'wide-gap-{idx}-{j}.json').write_text(json.dumps(longdata['bound'],separators=(',',':'))+'\n')
    file.write_text(json.dumps(rec,separators=(',',':'))+'\n')
    allpoints=set();reports=[]
    for j,z in enumerate(rec['classes']):
        obstruction=root/f'wide-orbit-sieve-{idx}-{j}.json'
        if obstruction.exists():
            v=json.loads(obstruction.read_bytes())
            if not v['surviving']:
                from verify_orbit_sieve import replay
                assert v['abc']==abc and v['squarefree']==z['squarefree'] and replay(v)
                reports.append(dict(squarefree=z['squarefree'],orbit_obstruction=v));continue
        sq=next((op for op in z['legs'] if op[1]==1),None)
        if sq:
            extra=square_case(abc,z,sq);allpoints.update(extra);reports.append(dict(squarefree=z['squarefree'],square_leg=sq,direct_points=extra));continue
        if needs(z):raise ValueError(f'no second unit at {idx}/{j}')
        dst=root/f'wide-gap-{idx}-{j}.json'
        if not dst.exists():run(idx,j)
        gap=json.loads(dst.read_bytes());assert gap['index']==idx and gap['squarefree']==z['squarefree'] and gap['pairs']>0 and int(gap['max_q'])<10**281
        reports.append(gap)
    w10_follow.records=fast_records;z=w10_follow.search(abc,10**285,10**8)
    w10_follow.records=pell_fibers.records;w=w10_follow.search(abc,10**285,10**8)
    assert w['status']==z['status']=='completed' and z['marks']==w['marks'];allpoints.update(z['marks'])
    assert set(map(tuple,base['marks']))<=allpoints
    # Recompute the full admissible set independently of the Pell-unit selection.
    row=rank_record(idx,abc)
    sel,S,_,_=classes(abc,row['reduced']);_,vs=kernel(sel);a,b,c=abc;n=len(S);allowed=set()
    for v in vs:
        w,u=divmod(v,1<<n);ds=tuple(integer(x^mask(q,S),S) for x,q in ((w^u,b*c),(w,a*c),(u,a*b)))
        if min(ds)>0 and all(necessary(p,abc,ds) for p in set(S[1:])|{2}):allowed.add(ds)
    assert allowed==set(tuple(r['squarefree']) for r in reports) and len(allowed)==len(reports)
    summary=dict(index=idx,abc=abc,selmer=sel,full_selmer_classes=len(vs),allowed=len(allowed),class_bounds=reports,finite_exponent=285,norm_candidates=z['norms'],marks=sorted(allpoints))
    dest=root/f'wide-independent-complete-{idx}.json';dest.write_text(json.dumps(summary,separators=(',',':'))+'\n');print('GLOBAL',idx,abc,len(allowed),sum(g.get('pairs',0) for g in reports),z['norms'],summary['marks'],flush=True)

if __name__=='__main__':
    for i in map(int,sys.argv[1:]):
        try:finish(i)
        except Exception as e:print('UNRESOLVED',i,str(e),flush=True)
