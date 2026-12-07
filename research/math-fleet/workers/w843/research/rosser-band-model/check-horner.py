"""Run and audit the independent ordinary-kernel transition equalities for the sieve."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

mode = sys.argv[1]
src = Path('generated').resolve()
out = (Path('results')/('peers' if mode=='bounded-peers' else 'bounded-pilot') if mode in {'bounded-peers','bounded-pilot'} else Path('results')).resolve()
objects = out/'objects'
logs = out/'logs'
for folder in (out, objects, logs):
    folder.mkdir(exist_ok=True, parents=True)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def save(p, v):
    p.write_text(json.dumps(v, indent=2, sort_keys=True)+'\n',encoding='utf-8',newline='\n')

lean = shutil.which('lean')
version = subprocess.check_output([lean,'--version'],text=True).strip()
if '4.33.1' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
    raise ValueError('incorrect native kernel: '+version)
rows={r['name']:r for r in json.loads((src/'manifest.json').read_bytes())}
records={}
env=dict(os.environ, LEAN_PATH=str(objects))
allowed={'propext','Classical.choice','Quot.sound'}

def run(name):
    if name in records:
        return
    row=rows[name]
    source=src/(name+'.lean')
    if digest(source)!=row['sha256'] or source.stat().st_size!=row['bytes']:
        raise ValueError('source integrity: '+name)
    code=source.read_text(encoding='utf-8')
    actual=re.findall(r'(?m)^#print axioms (\S+)$',code)
    if actual!=row['declarations'] or re.search(r'(?m)^\s*(?:sorry|admit|axiom)\b',code):
        raise ValueError('declaration integrity: '+name)
    for dep in re.findall(r'(?m)^import ([\w.]+)$',code):
        if dep in rows:
            run(dep)
    target=objects/(name+'.olean')
    command=[lean,'-j1','-DwarningAsError=true','--root='+str(src),'-o',str(target),str(source)]
    start=time.monotonic()
    proc=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
    log=logs/(name+'.log')
    log.write_bytes(proc.stdout)
    text=proc.stdout.decode('utf-8','replace')
    axes={}
    for line in text.splitlines():
        if not line.strip():
            continue
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line.strip())
        closed=re.fullmatch(r"'([^']+)' does not depend on any axioms",line.strip())
        if not (match or closed):
            continue
        decl=(match or closed).group(1)
        axes[decl]=[a.strip() for a in match.group(2).split(',')] if match else []
    expected_lines=len([x for x in text.splitlines() if x.strip()])==len(actual)
    ok=proc.returncode==0 and target.is_file() and target.stat().st_size>0 and list(axes)==actual and expected_lines and all(set(a)<=allowed for a in axes.values())
    records[name]=dict(status='ACCEPTED' if ok else 'FAILED',exit=proc.returncode,
        source_sha256=digest(source),object_sha256=digest(target) if target.is_file() else None,
        log_sha256=digest(log),lean=version,command=command,seconds=round(time.monotonic()-start,4),axioms=axes)
    save(out/'records.json',records)
    print('W843_ORDINARY_HORNER',name,records[name]['status'],proc.returncode,records[name]['seconds'],flush=True)
    if not ok:
        print(text[:16000],flush=True)
        raise ValueError('kernel or axiom audit: '+name)

def restore():
    shards=sorted(Path('shards').glob('part-*'))
    if len(shards)!=4:
        raise ValueError('incomplete shard set')
    for shard in shards:
        receipt=json.loads((shard/'result.json').read_bytes())
        if not receipt['complete'] or receipt['worker']!=os.environ['GITHUB_SHA'] or receipt['lean']!=version:
            raise ValueError('wrong shard identity')
        for name,rec in json.loads((shard/'records.json').read_bytes()).items():
            if name not in rows or rec['source_sha256']!=rows[name]['sha256'] or rec['status']!='ACCEPTED' or rec['exit']!=0:
                raise ValueError('source or verdict changed')
            obj=shard/'objects'/(name+'.olean')
            log=shard/'logs'/(name+'.log')
            if digest(obj)!=rec['object_sha256'] or digest(log)!=rec['log_sha256']:
                raise ValueError('shard bytes changed')
            if name in records and rec['object_sha256']!=records[name]['object_sha256']:
                raise ValueError('inconsistent duplicate imported object')
            for adjacent in (shard/'objects').glob(name+'.olean*'):
                shutil.copyfile(adjacent,objects/adjacent.name)
            shutil.copyfile(log, logs/log.name)
            records[name]=rec
    edges={f'HornerEdge{k:03}' for k in range(81)}
    if not edges<=set(records):
        raise ValueError('missing independent transition proof')

if mode=='bounded-peers':
    todo=['MaskPaths','RowPopulation']
elif mode=='bounded-pilot':
    todo=['HornerBoundedEdge000','HornerBoundedEdge043','HornerBoundedEdge080']
elif mode=='pilot':
    todo=['HornerEdge000','HornerEdge043','HornerEdge080']
elif mode=='shard':
    index=int(sys.argv[2])
    if index not in range(4):
        raise ValueError(index)
    todo=[f'HornerEdge{k:03}' for k in range(81) if k%4==index]
elif mode=='join':
    restore()
    todo=['HornerFull']
else:
    raise ValueError(mode)
for name in todo:
    run(name)
save(out/'records.json',records)
save(out/'result.json',dict(mode=mode,worker=os.environ['GITHUB_SHA'],complete=True,
     transitions_checked=sum(n.startswith('HornerEdge') for n in records),targets=todo,lean=version))
