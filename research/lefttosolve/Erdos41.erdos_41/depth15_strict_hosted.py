"""Independent fixed-threshold replay: old pair sums and ordinary differences only."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import comb
import os
from pathlib import Path
import subprocess
import time

# Transport only. The candidate pool, costs, counts and extension verifier are independent.
from depth15_hosted import head,push_file,read_at

ROOT=Path('research/lefttosolve/Erdos41.erdos_41')
RECEIPTS=ROOT/'receipts'
PRICE=Fraction(154,243)
PLAN_FILE=ROOT/'Depth15IndependentRequest.json'


def triple_count(points):
    return len({a+b+c for a,b,c in combinations_with_replacement(points,3)})


def prefixes(n,price):
    levels=[[(0,)]]
    for i in range(2,n+1):
        cap=(price.numerator*i**3-1)//price.denominator
        rows=[]
        for row in levels[-1]:
            for x in range(row[-1]+1,cap+1):
                v=row+(x,)
                if triple_count(v)==comb(i+2,3):rows.append(v)
        levels.append(rows)
    return [1]+list(map(len,levels)),levels[-1]


def digest(seeds):
    # Text encoding and lexical enumeration are deliberately different from the optimizer.
    data='\n'.join(','.join(map(str,row)) for row in seeds)+'\n'
    return sha256(data.encode()).hexdigest()


def check_sources(config):
    for name,value in config['source_sha256'].items():
        if sha256((ROOT/name).read_bytes()).hexdigest()!=value:raise ValueError(name+' hash mismatch')


def path(number):
    return RECEIPTS/f'depth15-independent-{number}.json'


def load(rev,config,number):
    state=read_at(rev,path(number))
    if state is None:return None
    a,b=config['ranges'][number]
    if (state['epoch']!=config['epoch'] or state['range']!=[a,b] or
            state['pool_sha256']!=config['pool_sha256'] or state['source_sha256']!=config['source_sha256'] or
            not a<=state['next_seed']<=b or len(state['counts_from_depth5'])!=11 or
            state['complete']!=(state['next_seed']==b)):
        raise ValueError('incompatible independent checkpoint')
    return state


def native(depth,price,seed=()):
    result=subprocess.run(['./depth15_pair_replay',str(depth),str(price.numerator),
        str(price.denominator),'1',*map(str,seed)],check=True,text=True,capture_output=True)
    lines=result.stdout.strip().splitlines()
    if not lines:raise ValueError('independent checker returned no levels')
    counts=list(map(int,lines[0].split()))
    if len(counts)!=depth+1 or len(lines)!=(2 if counts[-1] else 1):raise ValueError('invalid native levels')
    row=list(map(int,lines[1].split())) if counts[-1] else None
    if row is not None:
        if (len(row)!=depth or row!=sorted(set(row)) or row[0]!=0 or
            triple_count(row)!=comb(depth+2,3) or max(Fraction(a,i**3) for i,a in enumerate(row,1))>=price):
            raise ValueError('direct witness check failed')
    return counts,row


def calibrate():
    for n,p in ((2,Fraction(1,8)),(3,Fraction(1,7)),(4,Fraction(15,64)),
                (5,Fraction(15,64)),(6,Fraction(33,125)),(7,Fraction(104,343))):
        direct,rows=prefixes(n,p)
        actual,_=native(n,p)
        if actual!=direct:raise ValueError('unseeded brute-force calibration failed')
        if n>=5:
            _,seeds=prefixes(5,p)
            for seed in seeds[::max(1,len(seeds)//8)]:
                counts,_=native(n,p,seed)
                if counts[n]!=sum(v[:5]==seed for v in rows):
                    raise ValueError('seeded brute-force calibration failed')
    print('direct unordered-triple calibration passed',flush=True)


def run(number,minutes):
    cfg=json.loads(PLAN_FILE.read_text());check_sources(cfg)
    _,seeds=prefixes(5,PRICE)
    if len(seeds)!=cfg['total'] or digest(seeds)!=cfg['pool_sha256']:raise ValueError('pool mismatch')
    # The first worker checks both fixed-prefix and unrestricted variants directly on small domains.
    if number==0:calibrate()
    a,b=cfg['ranges'][number]
    state=load(head(),cfg,number)
    if state is None:
        state={'epoch':cfg['epoch'],'fixed_strict_price':str(PRICE),'range':[a,b],'next_seed':a,
               'counts_from_depth5':[0]*11,'pool_sha256':cfg['pool_sha256'],
               'source_sha256':cfg['source_sha256'],'complete':False,'active_seconds':0}
    if state.get('counterexample'):raise ValueError('prior counterexample recorded')
    if state['complete']:return
    state['workflow_url']=f'https://github.com/{os.environ["GITHUB_REPOSITORY"]}/actions/runs/{os.environ["GITHUB_RUN_ID"]}'
    state['compiler']=subprocess.check_output(['c++','--version'],text=True).splitlines()[0]
    state['binary_sha256']=sha256(Path('depth15_pair_replay').read_bytes()).hexdigest()
    deadline=time.monotonic()+minutes*60
    while state['next_seed']<b and time.monotonic()<deadline:
        start=time.monotonic();first=state['next_seed'];limit=min(deadline,start+240)
        while state['next_seed']<b and time.monotonic()<limit:
            seed=seeds[state['next_seed']]
            counts,row=native(15,PRICE,seed)
            if counts[5]!=1:raise ValueError('normalized seed not admitted')
            state['counts_from_depth5']=[x+y for x,y in zip(state['counts_from_depth5'],counts[5:])]
            state['next_seed']+=1
            if row is not None:
                state['counterexample']=row
                break
        if state['next_seed']==first:break
        state['complete']=state['next_seed']==b
        state['active_seconds']=round(state['active_seconds']+time.monotonic()-start,3)
        push_file(path(number),state,f'Erdos41: replay strict depth-15 range {number} through {state["next_seed"]} (root 1 sorry)')
        print('fixed-threshold checkpoint',number,state['next_seed'],b,flush=True)
        if state.get('counterexample'):raise ValueError('a row strictly below the claimed optimum was found')


def tally():
    cfg=json.loads(PLAN_FILE.read_text());check_sources(cfg)
    rev=head()
    states=[load(rev,cfg,i) for i in range(4)]
    if any(s is None or not s['complete'] for s in states):
        print('independent fixed-threshold coverage incomplete');return
    levels,seeds=prefixes(5,PRICE)
    if digest(seeds)!=cfg['pool_sha256'] or len(seeds)!=cfg['total']:raise ValueError('wrong pool')
    pos=0
    for s in states:
        if s['range'][0]!=pos or s['next_seed']!=s['range'][1] or s.get('counterexample'):
            raise ValueError('inconsistent coverage')
        pos=s['next_seed']
    totals=[sum(s['counts_from_depth5'][j] for s in states) for j in range(11)]
    if pos!=len(seeds) or totals[0]!=len(seeds) or totals[-1]!=0:raise ValueError('nonempty final level or missing coverage')
    counts=levels[:-1]+totals
    origin=read_at(rev,RECEIPTS/'depth15-exhaustive.json')
    row=origin['row']
    if (len(row)!=15 or row!=sorted(set(row)) or triple_count(row)!=680 or
        max(Fraction(a,i**3) for i,a in enumerate(row,1))!=PRICE):raise ValueError('upper check failed')
    receipt={'scope':'independent complete strict DFS with pair-difference predicate',
             'depth':15,'optimum':str(PRICE),'upper_witness':row,'distinct_witness_triples':680,
             'strict_caps':[(154*i**3-1)//243 for i in range(1,16)],'strict_depth_counts':counts,
             'strict_visited_prefixes':sum(counts),'pool_sha256':cfg['pool_sha256'],
             'shards':pos,'source_sha256':cfg['source_sha256'],'ranges':cfg['ranges'],
             'compiler':sorted({s['compiler'] for s in states}),
             'workflow_urls':sorted({s['workflow_url'] for s in states}),
             'native_command':'./depth15_pair_replay 15 154 243 1 A1 A2 A3 A4 A5',
             'hosted_active_seconds':sum(s['active_seconds'] for s in states)}
    push_file(RECEIPTS/'depth15-independent-complete.json',receipt,
              'Erdos41: independently verify exact depth-15 optimum 154/243 (root 1 sorry)')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--shard',type=int,choices=range(4))
    parser.add_argument('--minutes',type=int,default=75)
    parser.add_argument('--calibrate',action='store_true')
    args=parser.parse_args()
    if args.calibrate:calibrate()
    elif args.shard is None:tally()
    else:run(args.shard,args.minutes)
