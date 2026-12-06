"""Decide the normalized 17-site cubic deadline at 7/10, and optimize below it."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import tempfile
import time

from depth15_hosted import PROBLEM, RECEIPTS, fingerprint, head, read_at
from depth15_search import b3, cost
from depth16_global_optimize import push_file
from depth16_strict import FLAGS

N = 17
LIMIT = Fraction(7, 10)
# Strictly between 7/10 and its least possible larger cubic grid price at ranks 1..17.
INITIAL = Fraction(700001, 1000000)
assert all(INITIAL <= Fraction(int(LIMIT*i**3)+1, i**3) for i in range(1,N+1))
PLAN = PROBLEM/'Depth17SevenTenthsRequest.json'
FIXED_FOUR = (0,3,8,26)
FIXED_FIVE = (0,3,18,26,43)


def make_pool():
    rows=[(0,)]
    for n in range(2,6):
        rows=[(*r,x) for r in rows for x in range(r[-1]+1,int(LIMIT*n**3)+1) if b3((*r,x))]
    others=[r for r in rows if r[:4]!=FIXED_FOUR and r!=FIXED_FIVE]
    stride=7919
    while gcd(stride,len(others))!=1:
        stride+=1
    return rows,[others[j*stride % len(others)] for j in range(len(others))]


def generated():
    source=(PROBLEM/'depth15_seed.cpp').read_text()
    for a,b in [('constexpr int length = 15;','constexpr int length = 17;'),
                ('constexpr int maximum_value = 2800;','constexpr int maximum_value = 3500;')]:
        assert source.count(a)==1
        source=source.replace(a,b)
    return source


def manifest():
    all_rows,pool=make_pool()
    return {'epoch':'rank17-7-of-10-v1','limit':str(LIMIT),'strict_initial':str(INITIAL),
            'source_sha256':{n:fingerprint(PROBLEM/n) for n in
                ['depth15_seed.cpp','depth15_search.py','rank17_global_seven_tenths.py']},
            'generated_cpp_sha256':sha256(generated().encode()).hexdigest(),
            'all_five_roots':len(all_rows),'delegated_four_root':list(FIXED_FOUR),
            'delegated_five_root':list(FIXED_FIVE),'searched_roots':len(pool),
            'pool_sha256':sha256(bytes(x for row in pool for x in row)).hexdigest(),
            'ranges':[[len(pool)*i//4,len(pool)*(i+1)//4] for i in range(4)]}


def checked_pool():
    plan=json.loads(PLAN.read_text())
    assert {k:v for k,v in plan.items() if k!='lease'}==manifest()
    return plan,make_pool()[1]


def compile_worker(stage):
    source=stage/'rank17.cpp'
    exe=stage/'rank17'
    source.write_text(generated())
    cmd=['c++',*FLAGS,str(source),'-o',str(exe)]
    subprocess.run(cmd,check=True)
    return exe,cmd


def receipt(i):
    return RECEIPTS/f'rank17-global-seven-tenths-shard-{i}.json'


def validate(s,p,span):
    assert s['epoch']==p['epoch'] and s['pool_sha256']==p['pool_sha256'] and s['range']==span
    assert span[0]<=s['next_seed']<=span[1] and s['complete']==(s['next_seed']==span[1])
    assert s['nodes']>=s['next_seed']-span[0]
    if s['row'] is None:
        assert Fraction(s['best'])==INITIAL
    else:
        row=s['row']
        assert len(row)==N and row==sorted(set(row)) and row[0]==0 and b3(row)
        assert cost(row)==Fraction(s['best'])<=LIMIT


def worker(shard,minutes):
    p,pool=checked_pool()
    span=p['ranges'][shard]
    s=read_at(head(),receipt(shard)) or {
        'epoch':p['epoch'],'range':span,'next_seed':span[0],'pool_sha256':p['pool_sha256'],
        'nodes':0,'seconds':0.0,'complete':False,'row':None,'best':str(INITIAL)}
    validate(s,p,span)
    if s['complete']:return
    with tempfile.TemporaryDirectory() as staging:
        exe,cmd=compile_worker(Path(staging))
        s.update(source_commit=os.environ['GITHUB_SHA'],compiler=subprocess.check_output(['c++','--version'],text=True).splitlines()[0],
                 compile_command=cmd,executable_sha256=fingerprint(exe),generated_cpp_sha256=p['generated_cpp_sha256'],
                 workflow='https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+os.environ['GITHUB_RUN_ID'])
        start=last=time.monotonic()
        for j in range(s['next_seed'],span[1]):
            row=pool[j]
            bound=Fraction(s['best'])
            args=[str(exe),str(bound.numerator),str(bound.denominator),*map(str,row)]
            out=subprocess.check_output(args,text=True).splitlines()
            assert 1<=len(out)<=2
            nodes=int(out[0]); assert nodes>0
            improved=len(out)==2
            if improved:
                best=list(map(int,out[1].split()))
                assert tuple(best[:5])==row and len(best)==N and best==sorted(set(best))
                assert b3(best) and cost(best)<bound
                s['row']=best
                s['best']=str(cost(best))
            s['nodes']+=nodes
            s['next_seed']=j+1
            s['complete']=j+1==span[1]
            now=time.monotonic()
            expired=now-start>=60*minutes
            if improved or s['complete'] or expired or now-last>=8*60:
                s['seconds']=round(s['seconds']+now-last,3)
                validate(s,p,span)
                push_file(receipt(shard),s,
                    f"Erdos41: search rank-17 7/10 shard {shard} through root {j+1} (root 1 sorry)")
                last=now
            if expired:return


def tally():
    p,_=checked_pool()
    snap=head()
    states=[read_at(snap,receipt(i)) for i in range(4)]
    for s,span in zip(states,p['ranges']):
        if s:validate(s,p,span)
    if any(not s or not s['complete'] for s in states):
        print('At least one global shard has remaining roots.')
        return
    delegated=[read_at(snap,RECEIPTS/n) for n in
        ['depth17-four-prefix-03826.json','depth17-optimal16-five-prefix.json']]
    if any(not s or not s['complete'] for s in delegated):
        print('Global complementary ranges complete; waiting for the tracked four-prefix lease.')
        return
    assert tuple(delegated[0]['prefix'])==FIXED_FOUR and tuple(delegated[1]['prefix'])==FIXED_FIVE
    # The four-prefix worker carries its initial feasible bound and every update.
    for s in delegated:
        assert Fraction(*s['initial'])>LIMIT
    candidates=[s['row'] for s in states if s['row']]
    for s in delegated:
        datum=s.get('best') or s.get('best_witness') or s.get('row')
        if isinstance(datum,dict):
            datum=datum['row']
        if datum is not None:
            assert len(datum)==N and datum==sorted(set(datum)) and datum[0]==0 and b3(datum)
            if cost(datum)<=LIMIT: candidates.append(datum)
        else:
            assert Fraction(*s.get('price',s['initial']))>LIMIT
    best=min(candidates,key=cost,default=None)
    result={'snapshot':snap,'scope':'all normalized increasing rank-17 B3 rows under the 7/10 inclusive cubic deadline',
            'status':'global optimum' if best else 'infeasible','limit':str(LIMIT),'optimum':str(cost(best)) if best else None,
            'witness':best,'all_five_roots':p['all_five_roots'],'searched_roots':p['searched_roots'],
            'new_nodes':sum(s['nodes'] for s in states),'pool_sha256':p['pool_sha256'],
            'shard_receipts':[str(receipt(i)) for i in range(4)],
            'delegated_receipts':['depth17-four-prefix-03826.json','depth17-optimal16-five-prefix.json']}
    push_file(RECEIPTS/'rank17-global-seven-tenths.json',result,
        'Erdos41: complete the universal rank-17 7/10 deadline decision (root 1 sorry)')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--manifest',action='store_true')
    p.add_argument('--shard',type=int,choices=range(4))
    p.add_argument('--minutes',type=float,default=70)
    args=p.parse_args()
    if args.manifest: print(json.dumps(manifest(),indent=2))
    elif args.shard is None:tally()
    else:worker(args.shard,args.minutes)
