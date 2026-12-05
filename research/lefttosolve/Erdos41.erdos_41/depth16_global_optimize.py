"""Globally optimize rank sixteen below a checked incumbent, reusing exhausted seeds."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time

from depth15_hosted import PROBLEM, RECEIPTS, fingerprint, head, push_file as push_receipt, read_at
from depth15_search import b3, cost
from depth16_strict import FLAGS

REQUEST = PROBLEM / 'Depth16OptimizeRequest.json'


def push_file(path, obj, message):
    """Check the live ref again after an ambiguous transient GitHub failure."""
    transient = ('internal server error', 'bad gateway', 'service unavailable',
                 'gateway timeout', 'http 500', 'http 502', 'http 503', 'http 504',
                 'error: 500', 'error: 502', 'error: 503', 'error: 504',
                 'connection reset', 'timed out', 'remote end hung up')
    for attempt in range(5):
        try:
            # This reads the remote receipt before every push and accepts it
            # immediately when the preceding attempt actually landed.
            return push_receipt(path, obj, message)
        except (RuntimeError, subprocess.CalledProcessError) as error:
            detail = (str(error) + ' ' + (getattr(error, 'stderr', '') or '')).lower()
            if attempt == 4 or not any(marker in detail for marker in transient):
                raise
            print(f'Transient receipt transport failure; checking remote again in {5*(attempt+1)}s', flush=True)
            time.sleep(5*(attempt+1))


def prepare():
    p=json.loads(REQUEST.read_text())
    assert p['sources']=={name:fingerprint(PROBLEM/name) for name in p['sources']}
    initial=tuple(p['incumbent'])
    bound=Fraction(p['threshold'])
    assert len(initial)==16 and initial==tuple(sorted(set(initial))) and initial[0]==0
    assert b3(initial) and cost(initial)==bound
    pool=[(0,)]
    for k in range(2,6):
        cap=(bound.numerator*k**3-1)//bound.denominator
        pool=[s+(v,) for s in pool for v in range(s[-1]+1,cap+1) if b3(s+(v,))]
    assert len(pool)==p['all_five_prefixes']
    pool=[pool[i*p['stride']%len(pool)] for i in range(len(pool))]
    assert len(set(pool))==len(pool) and sha256(b''.join(map(bytes,pool))).hexdigest()==p['all_pool_sha256']
    covered=set()
    for file,expected in p['previous_searches'].items():
        path=RECEIPTS/file
        assert fingerprint(path)==expected
        result=json.loads(path.read_text())
        records=result.get('records',result.get('seeds'))
        active_bound=result.get('bound')
        if active_bound is None:
            active_bound=Fraction(*result.get('price',result.get('strict_incumbent')))
        final_row=result.get('row',result.get('final_row',result.get('final_incumbent')))
        assert len(final_row)==16 and b3(final_row) and cost(final_row)==Fraction(active_bound)>=bound
        for record in records:
            seed=tuple(record.get('seed',record.get('prefix')))
            assert len(seed)==5 and record.get('visits',record.get('visited'))>0
            covered.add(seed)
    pool=[r for r in pool if r not in covered]
    assert p['remaining']==len(pool)
    assert sha256(b''.join(map(bytes,pool))).hexdigest()==p['remaining_pool_sha256']
    cuts=[i*len(pool)//len(p['ranges']) for i in range(len(p['ranges'])+1)]
    assert p['ranges']==[list(t) for t in zip(cuts,cuts[1:])]
    return p,pool


def compile_global(p,stage):
    original=(PROBLEM/'depth15_seed.cpp').read_text()
    assert sha256(original.encode()).hexdigest()==p['base_cpp_sha256']
    changes={'constexpr int length = 15;':'constexpr int length = 16;',
             'constexpr int maximum_value = 2800;':'constexpr int maximum_value = 3000;'}
    for old,new in changes.items():
        assert original.count(old)==1
        original=original.replace(old,new)
    assert sha256(original.encode()).hexdigest()==p['generated_cpp_sha256']
    assert (Fraction(p['threshold'])*16**3).numerator//(Fraction(p['threshold'])*16**3).denominator<=3000
    source,exe=stage/'depth16.cpp',stage/'depth16'
    source.write_text(original)
    subprocess.run(['c++',*FLAGS,str(source),'-o',str(exe)],check=True)
    return exe


def path_for(i):
    return RECEIPTS/f'depth16-global-395-576-shard-{i}.json'


def validate(st,p,span):
    a,b=span
    assert st['range']==span and st['epoch']==p['epoch'] and st['pool_sha256']==p['remaining_pool_sha256']
    assert a<=st['next_seed']<=b and st['complete']==(st['next_seed']==b)
    assert st['nodes']>=st['next_seed']-a
    row=st['best_row']
    assert len(row)==16 and row==sorted(set(row)) and row[0]==0 and b3(row)
    assert cost(row)==Fraction(st['best_price'])<=Fraction(p['threshold'])


def work(i,minutes):
    p,pool=prepare()
    span=p['ranges'][i]
    a,b=span
    old=read_at(head(),path_for(i))
    st=old if old else dict(epoch=p['epoch'],range=span,next_seed=a,nodes=0,complete=False,
                            pool_sha256=p['remaining_pool_sha256'],elapsed_seconds=0,
                            best_price=p['threshold'],best_row=p['incumbent'])
    validate(st,p,span)
    if st['complete']:
        print(f'shard {i} already complete',flush=True)
        return
    exe=compile_global(p,Path(os.environ['RUNNER_TEMP']))
    st.update(binary_sha256=fingerprint(exe),flags=list(FLAGS),
              compiler=subprocess.check_output(['c++','--version'],text=True).splitlines()[0],
              workflow='https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+os.environ['GITHUB_RUN_ID'])
    started=last=time.monotonic()
    past=st['elapsed_seconds']
    bound=Fraction(st['best_price'])
    for k in range(st['next_seed'],b):
        seed=pool[k]
        r=subprocess.run([str(exe),str(bound.numerator),str(bound.denominator),*map(str,seed)],
                         capture_output=True,text=True,check=True).stdout.splitlines()
        assert len(r) in (1,2) and int(r[0])>0
        improved=len(r)==2
        if improved:
            row=list(map(int,r[1].split()))
            new=cost(row)
            assert row[:5]==list(seed) and b3(row) and len(row)==16 and new<bound
            bound=new
            st.update(best_row=row,best_price=str(bound))
        now=time.monotonic()
        st.update(next_seed=k+1,complete=k+1==b,nodes=st['nodes']+int(r[0]),
                  elapsed_seconds=round(past+now-started,3))
        expired=now-started>=minutes*60
        if improved or st['complete'] or expired or now-last>=480:
            validate(st,p,span)
            push_file(path_for(i),st,f'Erdos41: exhaust global rank-16 shard {i} through seed {k+1} at {bound} (root 1 sorry)')
            print(f"range={span} next={k+1} nodes={st['nodes']} best={bound}",flush=True)
            last=now
        if expired:
            return


def tally():
    p,_=prepare()
    rev=head()
    states=[]
    for i,span in enumerate(p['ranges']):
        st=read_at(rev,path_for(i))
        if st is None or not st['complete']:
            print(f'shard {i} pending; rerun to resume',flush=True)
            return
        validate(st,p,span)
        states.append(st)
    best=min(states,key=lambda st:Fraction(st['best_price']))
    result=dict(epoch=p['epoch'],scope='Exact global minimum over every normalized rank-16 integer B3 row',
                cutoff_convention='a_i / i^3, one-based ranks, zero-first normalization',
                snapshot_commit=rev,source_commit=os.environ['GITHUB_SHA'],best_price=best['best_price'],
                best_row=best['best_row'],new_nodes=sum(st['nodes'] for st in states),
                total_five_prefixes=p['all_five_prefixes'],reused=p['all_five_prefixes']-p['remaining'],
                previously_exhausted_receipts=p['previous_searches'],shards=[str(path_for(i)) for i in range(len(states))],
                workflow='https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+os.environ['GITHUB_RUN_ID'])
    push_file(RECEIPTS/'depth16-global-optimum.json',result,
              f"Erdos41: certify exact exhaustive rank-16 price {best['best_price']} (root 1 sorry)")
    print(json.dumps(result,indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--shard',type=int,choices=range(4))
    parser.add_argument('--minutes',type=int,default=75)
    parser.add_argument('--validate',action='store_true')
    args=parser.parse_args()
    if args.validate:
        p,pool=prepare()
        print(len(pool),p['remaining_pool_sha256'])
    elif args.shard is None:
        tally()
    else:
        work(args.shard,args.minutes)
