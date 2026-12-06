"""Exhaust the mandatory rank-12 equality face of the exact global 16-term minimax."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time

from depth15_hosted import PROBLEM, RECEIPTS, head, read_at
from depth15_search import b3, cost
from depth16_global_optimize import push_file

REQUEST = PROBLEM / 'Depth16MinimizerFace.json'
PRICE = Fraction(395, 576)
ANCHOR = 1185

def prepare():
    config = json.loads(REQUEST.read_text())
    assert [r for r in range(1,17) if (PRICE*r**3).denominator == 1] == [12]
    assert PRICE * 12**3 == ANCHOR
    cpp = PROBLEM / 'depth16_minimizer_anchor.cpp'
    assert sha256(cpp.read_bytes()).hexdigest() == config['cpp_sha256']
    source = PROBLEM / 'signed_anchor_minimizers.js'
    assert sha256(source.read_bytes()).hexdigest() == config['independent_js_sha256']
    pool = [(0,)]
    for rank in range(2,5):
        cap = PRICE.numerator * rank**3 // PRICE.denominator
        pool = [(*row,x) for row in pool for x in range(row[-1]+1,cap+1) if b3((*row,x,ANCHOR))]
    assert len(pool)==config['roots'] and sha256(b''.join(map(bytes,pool))).hexdigest()==config['pool_sha256']
    return config,pool

def shard_path(i):
    return RECEIPTS / f'depth16-minimizer-face-{i}.json'

def extendible(row):
    cap = PRICE.numerator * 17**3 // PRICE.denominator
    return [x for x in range(row[-1]+1,cap+1) if b3((*row,x))]

def worker(i,minutes):
    config,pool=prepare()
    cuts=config['ranges'][i]
    state=read_at(head(),shard_path(i)) or {
        'epoch':config['epoch'],'range':cuts,'next':cuts[0],'nodes':0,'rows':[],
        'complete':False,'pool_sha256':config['pool_sha256'],'replayed_positive_roots':[]}
    assert state['epoch']==config['epoch'] and state['range']==cuts
    assert cuts[0]<=state['next']<=cuts[1] and state['complete']==(state['next']==cuts[1])
    if state['complete']: return
    exe=Path(os.environ.get('RUNNER_TEMP','/tmp'))/f'w48-d16-face-{i}'
    compile_cmd=['c++','-std=c++17','-O3','-DNDEBUG',str(PROBLEM/'depth16_minimizer_anchor.cpp'),'-o',str(exe)]
    subprocess.run(compile_cmd,check=True)
    state.update(compiler=subprocess.check_output(['c++','--version'],text=True).splitlines()[0],
                 cpp_sha256=config['cpp_sha256'],binary_sha256=sha256(exe.read_bytes()).hexdigest(),
                 compile_command=compile_cmd,source_commit=os.environ['GITHUB_SHA'],
                 workflow='https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+os.environ['GITHUB_RUN_ID'])
    start=last=time.monotonic()
    for idx in range(state['next'],cuts[1]):
        fixed=pool[idx]
        cli=[str(exe),'16','395','576','12','1185','-1','0',*map(str,fixed[1:])]
        counted=json.loads(subprocess.check_output(cli,text=True))
        assert counted['n']==16 and counted['anchor_rank']==12 and counted['anchor']==ANCHOR
        assert counted['solutions']==len(counted['rows']) and counted['stop_on_solution']==0
        assert all(len(r)==16 and tuple(r[:4])==fixed and r[11]==ANCHOR and b3(r)
                   and r==sorted(set(r)) and cost(r)==PRICE for r in counted['rows'])
        if counted['rows'] or idx==cuts[0]:
            independent=json.loads(subprocess.check_output(['node',str(PROBLEM/'signed_anchor_minimizers.js'),
                '16','395','576',','.join(map(str,fixed))],text=True))
            assert sorted(independent['answers'])==sorted(counted['rows'])
            if counted['rows']: state['replayed_positive_roots'].append(list(fixed))
        state['rows'].extend(counted['rows'])
        state['nodes']+=sum(counted['nodes'])
        state['next']=idx+1
        state['complete']=state['next']==cuts[1]
        now=time.monotonic()
        expired=now-start>=minutes*60
        if counted['rows'] or state['complete'] or now-last>=500 or expired:
            push_file(shard_path(i),state,
                f"Erdos41: exhaust rank-16 optimal-face shard {i} through {idx+1}; {len(state['rows'])} minimizers (root 1 sorry)")
            last=now
        if expired: return

def tally():
    config,pool=prepare()
    snap=head()
    states=[read_at(snap,shard_path(i)) for i in range(4)]
    if any(s is None or not s['complete'] for s in states):
        print('Partial four-shard cover; subsequent lease resumes at the recorded cursor.')
        return
    for i,s in enumerate(states):
        assert s['epoch']==config['epoch'] and s['range']==config['ranges'][i] and s['next']==s['range'][1]
    rows=sorted(tuple(x) for s in states for x in s['rows'])
    assert rows and len(set(rows))==len(rows)
    for row in rows:
        assert len(row)==16 and b3(row) and cost(row)==PRICE and tuple(sorted(set(row)))==row
    ext=[[*r,x] for r in rows for x in extendible(r)]
    possible=[Fraction(v,k**3) for k in range(1,18)
              for v in [PRICE.numerator*k**3//PRICE.denominator+1]]
    rec={'snapshot':snap,'scope':'all normalized rank-16 minimizers and rank-17 equal-price continuations',
         'price':str(PRICE),'forced_rank':12,'forced_value':ANCHOR,'roots':len(pool),
         'native_nodes':sum(s['nodes'] for s in states),'minimizers':rows,
         'rank17_at_price':ext,'rank17_lower':str(PRICE if ext else min(possible)),
         'independent_positive_replay':'signed_anchor_minimizers.js on every root yielding a 16-point row',
         'shards':[str(shard_path(i)) for i in range(4)]}
    push_file(RECEIPTS/'depth16-all-minimizers.json',rec,
        f"Erdos41: classify all {len(rows)} global rank-16 minimizers; rank-17 floor {rec['rank17_lower']} (root 1 sorry)")

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--shard',type=int,choices=range(4))
    parser.add_argument('--minutes',type=float,default=52)
    args=parser.parse_args()
    if args.shard is None: tally()
    else: worker(args.shard,args.minutes)
