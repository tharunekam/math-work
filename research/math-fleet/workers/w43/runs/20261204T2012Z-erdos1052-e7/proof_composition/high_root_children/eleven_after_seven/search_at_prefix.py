"""Run a bounded Strong subtree after checking each supplied prime from the initial state."""
import argparse
import json
from pathlib import Path
import signal
from types import SimpleNamespace
import sys

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from search_sibling import analyze, frozen, generator, sha

parser=argparse.ArgumentParser()
parser.add_argument('primes',nargs='+',type=int)
parser.add_argument('--nodes',type=int,default=2000)
parser.add_argument('--seconds',type=int,default=20)
args=parser.parse_args()
if not 0<args.nodes<=50000 or not 0<args.seconds<=60:
    raise ValueError('Invalid bounded-run budget')
model=frozen.Model('high',(generator/'SevenArith.snapshot.lean').read_text(),2**21,7,16,8,True,True,mersenne_odd_tail=True,reserved_none=True)
states=[]
X,N=[23,137,547],3
for p in args.primes:
    entry=analyze(model,X,N)
    if p not in entry['children']:
        raise ValueError(f'Prime {p} is absent after {X}: {entry}')
    states.append(entry)
    X,N=[p]+X,p+1
out=root/'continuations'/('-'.join(map(str,args.primes)))
out.mkdir(parents=True,exist_ok=True)
record={'path_checks':states,'branch':analyze(model,X,N),'source_hashes':{str(p.name):sha(p) for p in [Path(__file__),generator/'durable_sharp_v8_noslot.py',generator/'sharp_model_base.py',generator/'SevenArith.snapshot.lean']}}
frozen.atomic_json(out/'path.json',record)
settings=SimpleNamespace(mode='high',seed_modulus=2**21,window_multiplier=16,cutoff_mantissa_bits=8,reserved_slot=True,three_path_mod3=True,zero_mod5=False,mersenne_odd_tail=True,mersenne_window=False,terminal_packing=False,reserved_singleton=False,reserved_none=True,chunk_nodes=1000,max_new_nodes=args.nodes,max_seconds=args.seconds,output=out)
checkpoint=out/'checkpoint.json'
if checkpoint.exists():
    state=json.loads(checkpoint.read_text())
    assert state['initial_X']==X and state['initial_N']==N
    settings.max_new_nodes-=state['entered_nodes']
    if state['status']=='COMPLETE_UNVERIFIED' or settings.max_new_nodes<=0:
        print(state['status'],state['entered_nodes'],state['closed_nodes']);raise SystemExit(0)
driver=frozen.Driver(settings)
if driver.state['entered_nodes']==0:
    driver.state['initial_X']=X;driver.state['initial_N']=N
    driver.state['frames']=[driver.frame(0,X,N,None,None,0)]
    driver.save()
signal.signal(signal.SIGTERM,frozen.stop_requested)
signal.signal(signal.SIGINT,frozen.stop_requested)
driver.run()
