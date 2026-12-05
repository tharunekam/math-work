"""Run or aggregate the four finite depth-15 shard ranges on the research branch."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from depth15_search import cost, shards, verify_row

PROBLEM = Path('research/lefttosolve/Erdos41.erdos_41')
RECEIPTS = PROBLEM / 'receipts'
BRANCH = 'research/math-fleet/w48'
PLAN = PROBLEM / 'Depth15HostedRequest.json'
SOURCES = ('depth15_search.py','depth15_seed.cpp','depth15_hosted.py')


def git(*args, data=None, env=None, check=True):
    return subprocess.run(['git',*map(str,args)],text=True,input=data,capture_output=True,
                          env=env,check=check)


def head():
    git('fetch','--quiet','--no-tags','origin',f'refs/heads/{BRANCH}')
    return git('rev-parse','FETCH_HEAD').stdout.strip()


def read_at(revision,path):
    r=git('show',f'{revision}:{path}',check=False)
    if r.returncode:
        if 'does not exist' in r.stderr or 'exists on disk, but not in' in r.stderr:
            return None
        raise RuntimeError(r.stderr)
    return json.loads(r.stdout)


def fingerprint(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def plan():
    obj=json.loads(PLAN.read_text())
    for name in SOURCES:
        if fingerprint(PROBLEM/name)!=obj['source_sha256'][name]:
            raise ValueError(f'hosted input hash mismatch for {name}')
    return obj


def shard_path(number):
    return RECEIPTS/f'depth15-hosted-{number}.json'


def push_file(path,obj,message):
    payload=json.dumps(obj,indent=2)+'\n'
    blob=git('hash-object','-w','--stdin',data=payload).stdout.strip()
    for attempt in range(12):
        parent=head()
        old=read_at(parent,path)
        if old==obj:return
        if old and 'next_seed' in old and old['next_seed']>=obj['next_seed']:
            raise RuntimeError(f'conflicting or newer checkpoint at {path}')
        with tempfile.TemporaryDirectory() as tmp:
            env=dict(os.environ,GIT_INDEX_FILE=f'{tmp}/index')
            git('read-tree',parent,env=env)
            git('update-index','--add','--cacheinfo',f'100644,{blob},{path}',env=env)
            tree=git('write-tree',env=env).stdout.strip()
        commit=git('commit-tree',tree,'-p',parent,'-m',message).stdout.strip()
        pushed=git('push','origin',f'{commit}:refs/heads/{BRANCH}',check=False)
        if not pushed.returncode:return
        races=('fetch first','non-fast-forward','cannot lock ref','failed to update ref','is at ')
        if not any(msg in pushed.stderr for msg in races):raise RuntimeError(pushed.stderr)
        time.sleep(min(2+attempt,10))
    raise RuntimeError('checkpoint push did not acquire the current branch head')


def good_row(obj):
    verify_row(obj['row'])
    value=cost(obj['row'])
    if value!=Fraction(obj['best']):raise ValueError('invalid witness cost')
    return value


def validated(revision,config,number):
    state=read_at(revision,shard_path(number))
    if state is None:return None
    a,b=config['ranges'][number]
    if (state['epoch']!=config['epoch'] or state['range']!=[a,b]
          or not a<=state['next_seed']<=b or state['complete']!=(state['next_seed']==b)):
        raise ValueError('incompatible shard receipt')
    good_row(state)
    return state


def run(number,minutes):
    config=plan()
    seq=shards()
    if len(seq)!=config['total'] or sha256(b''.join(bytes(s) for s in seq)).hexdigest()!=config['pool_sha256']:
        raise ValueError('seed pool mismatch')
    a,b=config['ranges'][number]
    revision=head()
    initial=read_at(revision,RECEIPTS/'depth15-progress.json')
    if initial['next_seed']!=config['prefix_count'] or initial['seed_pool_sha256']!=config['pool_sha256']:
        raise ValueError('frozen local prefix mismatch')
    state=validated(revision,config,number)
    if state is None:
        state={'epoch':config['epoch'],'range':[a,b],'next_seed':a,'visited':0,
               'best':initial['best'],'row':initial['row'],'complete':False,
               'active_seconds':0,'source_sha256':config['source_sha256']}
    if state['complete']:
        print(f'range {number} already complete');return
    state['workflow_url']=f'https://github.com/{os.environ["GITHUB_REPOSITORY"]}/actions/runs/{os.environ["GITHUB_RUN_ID"]}'
    state['compiler']=subprocess.check_output(['c++','--version'],text=True).splitlines()[0]
    state['binary_sha256']=fingerprint('depth15_seed')
    deadline=time.monotonic()+minutes*60
    while state['next_seed']<b and time.monotonic()<deadline:
        segment=time.monotonic()
        initial_index=state['next_seed']
        revision=head()
        peers=[validated(revision,config,j) for j in range(len(config['ranges']))]
        best=min([state,initial]+[p for p in peers if p is not None],key=good_row)
        bound=good_row(best);state.update(best=str(bound),row=best['row'])
        until=min(segment+240,deadline)
        while state['next_seed']<b and time.monotonic()<until:
            index=state['next_seed'];seed=seq[index]
            output=subprocess.check_output(['./depth15_seed',str(bound.numerator),str(bound.denominator),
                                            *map(str,seed)],text=True).strip().splitlines()
            if len(output) not in (1,2):raise ValueError('unexpected native output')
            state['visited']+=int(output[0])
            if len(output)==2:
                row=list(map(int,output[1].split()));verify_row(row);val=cost(row)
                if tuple(row[:5])!=seed or val>=bound:raise ValueError('native witness invalid')
                bound=val;state.update(best=str(val),row=row)
                print(f'improved {index}: {val} {row}',flush=True)
            state['next_seed']=index+1
            # Give a newly found best to other ranges promptly at the next checkpoint.
            if len(output)==2:break
        if state['next_seed']==initial_index:break
        state['active_seconds']=round(state['active_seconds']+time.monotonic()-segment,3)
        state['complete']=state['next_seed']==b
        prefix=state['next_seed']
        msg=f'Erdos41: exhaust depth-15 range {number} through seed {prefix}; bound {bound} (root 1 sorry)'
        push_file(shard_path(number),state,msg)
        print(f'checkpoint {number}: [{a},{prefix})/{b}, upper {bound}',flush=True)


def summarize():
    config=plan();revision=head()
    initial=read_at(revision,RECEIPTS/'depth15-progress.json')
    if not initial or initial['next_seed']!=config['prefix_count']:raise ValueError('invalid local prefix')
    states=[validated(revision,config,i) for i in range(len(config['ranges']))]
    covered=initial['next_seed']+sum(x['next_seed']-x['range'][0] for x in states if x)
    print(f'covered {covered} of {config["total"]}',flush=True)
    if any(x is None or not x['complete'] for x in states):return
    pos=initial['next_seed']
    for s in states:
        if s['range'][0]!=pos or s['range'][1]!=s['next_seed']:raise ValueError('coverage gap')
        pos=s['next_seed']
    if pos!=config['total']:raise ValueError('coverage incomplete')
    best=min([initial]+states,key=good_row)
    result={'epoch':config['epoch'],'scope':'complete exhaustive finite depth-15 optimization',
            'optimum':best['best'],'row':best['row'],'distinct_unordered_triples':680,
            'seed_total':pos,'pool_sha256':config['pool_sha256'],'source_sha256':config['source_sha256'],
            'local_prefix_end':initial['next_seed'],'ranges':[s['range'] for s in states],
            'node_visits':initial['visited']+sum(s['visited'] for s in states),
            'checker_runs':sorted({s['workflow_url'] for s in states})}
    push_file(RECEIPTS/'depth15-exhaustive.json',result,
              f'Erdos41: certify finite depth-15 optimum {best["best"]} (root 1 sorry)')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--shard',type=int,choices=range(4))
    ap.add_argument('--minutes',type=int,default=75)
    args=ap.parse_args()
    if args.shard is None:summarize()
    else:run(args.shard,args.minutes)
