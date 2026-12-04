#!/usr/bin/env python3
"""Resume a genuine top-level subtree with the exact existing Strong arithmetic."""
import argparse,hashlib,json,signal,sys
from pathlib import Path
from types import SimpleNamespace
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
generator=root.parents[2]/'generator'
sys.path.insert(0,str(generator))
import durable_sharp_v8_noslot as frozen


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def analyze(model, X, N):
    params=model.params(X)
    S,Z,O,_=params
    U,V=model.cutoff(X,params,N)
    known={p for p in X if N<=p}
    children=[p for p in model.range_candidates(X,O,S,N,U) if not model.skip(p,known,S,Z)]
    return {'X':X,'N':N,'U':U,'V':V,'children':children}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime',type=int,default=17)
    parser.add_argument('--target-nodes',type=int,default=10000)
    parser.add_argument('--seconds',type=int,default=45)
    options=parser.parse_args()
    if not 1<=options.target_nodes<=50000 or not 1<=options.seconds<=60:raise ValueError('Invalid bounded-run budget')
    args=SimpleNamespace(mode='high',seed_modulus=2**21,window_multiplier=16,cutoff_mantissa_bits=8,
        reserved_slot=True,three_path_mod3=True,zero_mod5=False,mersenne_odd_tail=True,mersenne_window=False,
        terminal_packing=False,reserved_singleton=False,reserved_none=True,chunk_nodes=1000,
        max_new_nodes=options.target_nodes,max_seconds=options.seconds,output=root/f'child_{options.prime}')
    model=frozen.Model('high',(generator/'SevenArith.snapshot.lean').read_text(),2**21,7,16,8,True,True,mersenne_odd_tail=True,reserved_none=True)
    entry=analyze(model,[11,7,5,23,137,547],12)
    if options.prime not in entry['children']:raise ValueError('Requested prime is absent from the actual root')
    X=[options.prime]+entry['X'];N=options.prime+1
    child=analyze(model,X,N)
    evidence={'root':entry,'child':child,'model_sources':{p:sha(generator/p) for p in ['durable_sharp_v8_noslot.py','sharp_model_base.py','SevenArith.snapshot.lean']},'sharp_sound_source_sha256':sha(root.parents[2]/'optimized/SevenHighStrong.lean'),'wrapper_sha256':sha(Path(__file__))}
    frozen.atomic_json(root/f'root_model_{options.prime}.json',evidence)
    checkpoint=args.output/'checkpoint.json'
    if checkpoint.exists():
        state=json.loads(checkpoint.read_text())
        if state['initial_X']!=X or state['initial_N']!=N:
            if state['entered_nodes'] or state['closed_nodes']:raise ValueError('Inconsistent resumed initial state')
        if state['status']=='COMPLETE_UNVERIFIED' or state['entered_nodes']>=options.target_nodes:
            print(json.dumps({'root':entry,'child':child,'status':state['status'],'entered':state['entered_nodes'],'closed':state['closed_nodes']},indent=2));return
        args.max_new_nodes=options.target_nodes-state['entered_nodes']
    driver=frozen.Driver(args)
    if driver.state['entered_nodes']==0:
        driver.state['initial_X']=X;driver.state['initial_N']=N
        driver.state['frames']=[driver.frame(0,X,N,None,None,0)];driver.save()
    signal.signal(signal.SIGTERM,frozen.stop_requested)
    signal.signal(signal.SIGINT,frozen.stop_requested)
    driver.run()

if __name__=='__main__':main()
