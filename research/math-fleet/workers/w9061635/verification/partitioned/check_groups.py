import fcntl
from collections import Counter
from check_fragments import build_leaf_modules
from check_tiny_groups import build_tiny_groups
import hashlib
import json
import os
import resource
import shutil
import subprocess
import sys
import time
from pathlib import Path

root = Path(__file__).resolve().parent
minimal = '--minimal' in sys.argv
core = (root / 'lowmem') if minimal else root
out = root / ('replay-minimal' if minimal else 'replay')
out.mkdir(exist_ok=True)
runlock = (root / 'replay' / 'running.lock').open('w')
if '--after-current' in sys.argv:
    print('Waiting for the current serial proof checker to release its lock', flush=True)
    fcntl.flock(runlock, fcntl.LOCK_EX)
else:
    fcntl.flock(runlock, fcntl.LOCK_EX | fcntl.LOCK_NB)
source = (root/'FullPartition.lean').read_text()
declarations = [s for s in source.splitlines() if s.startswith('theorem c') and ' : ModularSearch.holds ' in s]
tasks = json.loads((root/'partition-1400.json').read_text())
assert len(declarations) == len(tasks) == 3407
chunks = []
lo = count = 0
for i, (_,_,_,n,children) in enumerate(tasks):
    if children is None:
        count += n
    if count >= 7000 or i - lo >= 45 or i+1 == len(tasks):
        chunks.append((lo,i+1,count))
        lo = i+1
        count = 0
binary = root.parents[1]/'e1052-20261208/kernel-complete/lean-4.33.1-linux/bin/lean'
hotelf = '/dev/shm/w50-4331-elf'
hotinit = '/dev/shm/w50-4331-init'
env = dict(os.environ, LEAN_PATH=':'.join([str(out), str(core), hotinit]))
if Path(hotelf).is_dir():env['LD_LIBRARY_PATH'] = hotelf+':'+env.get('LD_LIBRARY_PATH','')
if minimal:
    for module in ('ExactCore', 'Residues', 'Modular', 'Tree'):
        obj = core/(module+'.olean')
        src = core/(module+'.lean')
        if obj.exists() and obj.stat().st_mtime >= src.stat().st_mtime:
            continue
        print('building minimal import', module, flush=True)
        with (core/(module+'.log')).open('w') as w:
            process = subprocess.run([str(binary), '-j1','-DElab.async=false','-M','1400','-o', obj.name, src.name], cwd=core, env=env,stdout=w,stderr=subprocess.STDOUT)
        if process.returncode:
            print((core/(module+'.log')).read_text(), flush=True);sys.exit(process.returncode)
# Build large transitive imports in RAM when disk pressure makes the shared volume slow.
# Mirror only successful objects to the durable workspace. Each object is authenticated on resume.
hot = Path('/dev/shm/w9061635-replay-cache') if '--hot' in sys.argv else out
hot.mkdir(exist_ok=True)
if hot != out:
    if not minimal:
        raise ValueError('--hot requires --minimal')
    for module in ('ExactCore', 'Residues', 'Modular', 'Tree'):
        shutil.copyfile(core/(module+'.olean'),hot/(module+'.olean'))
    env['LEAN_PATH'] = ':'.join([str(hot), str(core), hotinit])
tiny_from = next((int(x.split('=',1)[1]) for x in sys.argv if x.startswith('--tiny-from=')),None)
if tiny_from is not None:
    for mod in ('TinyTree','TinyBridge'):
        for target in {out,hot}:
            shutil.copyfile(root/'tiny'/(mod+'.olean'),target/(mod+'.olean'))
manifest = out/'verified.ndjson'
passed = {}
if manifest.exists():
    passed = {r['name']:r for r in map(json.loads, manifest.read_text().splitlines())}
sha = lambda b: hashlib.sha256(b).hexdigest()
print('scheduled',len(chunks),'groups and',sum(g[2] for g in chunks),'multiples',flush=True)
interruptions=Counter()
failures=out/'failures.ndjson'
if failures.exists():
    interruptions.update(r['name'] for r in map(json.loads,failures.read_text().splitlines()) if r['exitCode']==-9)
for group,(lo,hi,total) in enumerate(chunks):
    name = f'Part{group:03d}'
    prior = 'Tree' if group == 0 else f'Part{group-1:03d}'
    leaf_receipts=[]
    split_this = bool(passed.get(name,{}).get('leafModules')) or (name not in passed and interruptions[name]>=3 and minimal)
    tiny_enabled=tiny_from is not None and group >= tiny_from
    if split_this and not tiny_enabled:
        leaf_receipts = build_leaf_modules(name,lo,hi,declarations,tasks,binary,env,hot,out)
    external = {r['node'] for r in leaf_receipts}
    imports = ''.join('import '+r['name']+'\n' for r in leaf_receipts)
    tiny_receipts=[]
    group_lines={i:declarations[i] for i in range(lo,hi) if i not in external}
    if tiny_enabled:
        tiny_receipts=build_tiny_groups(name,lo,hi,declarations,tasks,binary,env,hot,out)
        imports+='import TinyBridge\n'+''.join('import '+r['name']+'\n' for r in tiny_receipts)
        for cert in tiny_receipts:
            for i in cert['nodes']:
                lhs=declarations[i].removesuffix('by decide +kernel')
                assert lhs!=declarations[i]
                group_lines[i]=lhs+'TinyA059958.original_holds TinyA059958.SearchPartitions.c'+str(i)
    body = f'import {prior}\n' + imports + 'namespace SearchPartitions\n' + '\n'.join(group_lines.values()) + '\n'
    if hi==len(tasks):
        body += f'theorem complete : RecordSearch.reject RecordSearch.cap RecordSearch.allowed 24 1 = true := ModularSearch.sound _ _ _ _ c{hi-1}\n'
    body += 'end SearchPartitions\n'
    if hi==len(tasks):body += '#print axioms SearchPartitions.complete\n'
    if minimal: body = 'prelude\n' + body
    src=out/(name+'.lean')
    src.write_text(body)
    dst=out/(name+'.olean')
    digest=sha(body.encode())
    if name in passed and dst.exists() and dst.stat().st_size >= 128 and dst.read_bytes().startswith(b'olean'+bytes([2])) and passed[name]['sourceSHA256']==digest and dst.exists() and sha(dst.read_bytes())==passed[name]['objectSHA256']:
        if hot != out:
            shutil.copyfile(dst, hot/dst.name)
        continue
    if hot != out:
        (hot/src.name).write_text(body)
    cmd = [str(binary),'-j1','-DElab.async=false','-M','1700','-o',dst.name,src.name]
    log=out/(name+'.log')
    for attempt in range(1,4):
        start=time.monotonic()
        with log.open('w') as w:
            process=subprocess.run(cmd,cwd=hot,env=env,stdout=w,stderr=subprocess.STDOUT)
        record={'name':name,'firstNode':lo,'lastNode':hi-1,'candidateMultiples':total,
                'sourceSHA256':digest,'command':cmd,'exitCode':process.returncode,
                'elapsedSeconds':round(time.monotonic()-start,3),'maxRSSKiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'stdout':log.read_text()}
        if tiny_receipts:
            record['tinyModules']=tiny_receipts
            record['transport']='TinyA059958.original_holds'
        if leaf_receipts:
            record['leafModules']=leaf_receipts
        if process.returncode==0:
            fresh = (hot/dst.name).read_bytes()
            if len(fresh)<128 or not fresh.startswith(b'olean'+bytes([2])):
                raise IOError('kernel did not emit a genuine Lean object for '+name)
            if hot != out:
                stage = dst.with_suffix('.olean.tmp')
                shutil.copyfile(hot/dst.name, stage)
                if sha(stage.read_bytes()) != sha((hot/dst.name).read_bytes()):
                    raise IOError('kernel object copy mismatch: '+name)
                stage.replace(dst)
                record['workDirectory'] = str(hot)
            record['objectSHA256']=sha(dst.read_bytes())
            with manifest.open('a') as w:
                w.write(json.dumps(record,ensure_ascii=False)+'\n')
                w.flush();os.fsync(w.fileno())
            print(name,total,record['elapsedSeconds'],flush=True)
            break
        with (out/'failures.ndjson').open('a') as w:
            w.write(json.dumps(record,ensure_ascii=False)+'\n')
        print('failed',name,process.returncode,log.read_text()[:220],flush=True)
        if process.returncode != -9 or attempt==3:
            sys.exit(1)
        time.sleep(15)
print('ALL GROUPS CHECKED',flush=True)
