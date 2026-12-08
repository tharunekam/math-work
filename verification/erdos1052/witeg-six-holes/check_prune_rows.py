"""Kernel-check the exact decision arithmetic for a compressed H3 trace.

Compile WitegPruneArithmetic.lean with the pinned compiler first. Supply an
absolute path to that compiler and the directory holding the resulting olean.
Successful per-row receipts are append-only and keyed to the input hashes.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from generate_prune import lean_row

LEAN_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
PAYLOAD_DIGEST = '1d7785416d9fe38f65d27128f885800e5e8cd57d014149a67886f914f3acef76'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def verify(row, args, env):
    w=row['w']
    text=lean_row(row)
    module=f'WitegPruneRow{w}'
    argv=[str(args.lean),'-j1','-DElab.async=false','-DwarningAsError=true',
          '-o',module+'.olean',module+'.lean']
    with tempfile.TemporaryDirectory(prefix='h3-prune-') as d:
        source=Path(d,module+'.lean')
        source.write_text(text)
        started=time.monotonic()
        p=subprocess.run(argv,cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        out=p.stdout
        target=module+'.checked'
        required=f"'{target}' depends on axioms: [propext]"
        success=p.returncode==0 and (required in out or f"'{target}' does not depend on any axioms" in out)
        return {'w':w, 'status':'checked' if success else 'failed',
                'counts':row['counts'],'lean_source_sha256':digest(text.encode()),
                'exit_code':p.returncode,'stdout':out,'command':argv,
                'elapsed_seconds':round(time.monotonic()-started,3)}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('receipt_dir',type=Path)
    parser.add_argument('--lean',type=Path,required=True)
    parser.add_argument('--module-dir',type=Path,required=True)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--shard',type=int,default=0)
    parser.add_argument('--num-shards',type=int,default=1)
    args=parser.parse_args()
    assert args.jobs>0 and 0<=args.shard<args.num_shards
    args.lean=args.lean.resolve()
    env=dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join(x for x in (str(args.module_dir.resolve()),env.get('LEAN_PATH')) if x)
    env['LEAN_NUM_THREADS']='1'
    version=subprocess.check_output([str(args.lean),'--version'],text=True,env=env).strip()
    assert '4.33.1' in version and LEAN_COMMIT in version
    archive_hash=digest(args.archive.read_bytes())
    payload=hashlib.sha256()
    with gzip.open(args.archive,'rb') as f:
        for chunk in iter(lambda:f.read(1024*1024),b''):
            payload.update(chunk)
    assert payload.hexdigest()==PAYLOAD_DIGEST
    root=Path(__file__).resolve().parent
    meta={'lean_version':version,'archive_sha256':archive_hash,
          'checker_sha256':digest((args.module_dir/'WitegPruneArithmetic.lean').read_bytes()),
          'generator_sha256':digest((root/'generate_prune.py').read_bytes()),
          'scope':'Arithmetic records only. Reaching each record and validating its terminal list and tag floors are separate obligations.',
          'shard':args.shard,'num_shards':args.num_shards}
    args.receipt_dir.mkdir(exist_ok=True,parents=True)
    manifest=args.receipt_dir/'inputs.json'
    if manifest.exists(): assert json.loads(manifest.read_text())==meta
    else: manifest.write_text(json.dumps(meta,sort_keys=True,indent=2)+'\n')
    log=args.receipt_dir/'rows.jsonl'
    checked=set()
    if log.exists():
        for line in log.read_text().splitlines():
            row=json.loads(line)
            if row['status']=='checked': checked.add(row['w'])
    failures=[]
    total=0
    with gzip.open(args.archive,'rt') as stream, log.open('a',buffering=1) as out, ThreadPoolExecutor(max_workers=args.jobs) as workers:
        active=set()
        def drain():
            done,pending=wait(active,return_when=FIRST_COMPLETED)
            for job in done:
                r=job.result()
                out.write(json.dumps(r,separators=(',',':'))+'\n')
                if r['status']=='checked': checked.add(r['w'])
                else: failures.append(r['w'])
            return pending
        for i,line in enumerate(stream):
            if i%args.num_shards!=args.shard: continue
            row=json.loads(line)
            total+=1
            if row['w'] in checked: continue
            active.add(workers.submit(verify,row,args,env))
            if len(active)>=args.jobs: active=drain()
        while active: active=drain()
    print('rows',total,'kernel-checked',len(checked),'failed',failures,flush=True)
    if failures or len(checked)!=total: raise SystemExit(1)

if __name__=='__main__':
    main()
