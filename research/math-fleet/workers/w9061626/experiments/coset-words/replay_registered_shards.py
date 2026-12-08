"""Replay the registered A325480 width-36 shards against hash-verified native prerequisites."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import fcntl
import errno
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / 'registered-shards'
EVIDENCE = ROOT / 'registered-replay'
WARM = Path('/tmp/clean')
CACHE = WARM / 'narrow'
BUILD = CACHE / 'registered'
TOOL = WARM / 'lean' / 'bin'
CORE = WARM / 'prime'
PARENTS = CACHE / 'check'
SEARCH = [BUILD, PARENTS, CORE, CACHE / 'objects', Path('/dev/shm/a239-lean-extra/lib/lean')]
ENV = dict(os.environ, LEAN_PATH=':'.join(map(str, SEARCH)), LEAN_NUM_THREADS='1')
RECORD_LOCK = threading.Lock()
EXPECTED = 'b0f8f5038f062340828a6f1cc7d4344b5a78e25d9b9f2a25b00166ad86ac7c7d'


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def write_json(path, obj):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(obj, indent=2) + '\n')
    tmp.replace(path)


def available():
    return int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines()
                    if l.startswith('MemAvailable:'))) * 1024


def append_evidence(filename, text):
    """Keep each original result before mirroring newly added bytes to shared storage."""
    with RECORD_LOCK:
        warm = BUILD / 'evidence' / filename
        with warm.open('a') as out:
            out.write(text)
        shared = EVIDENCE / filename
        try:
            existing = shared.stat().st_size if shared.is_file() else 0
            with warm.open('rb') as original, shared.open('ab') as mirror:
                original.seek(existing)
                shutil.copyfileobj(original, mirror)
        except OSError as err:
            if err.errno != errno.ENOSPC:
                raise


def progress(message):
    append_evidence('progress.txt', str(int(time.time())) + ' ' + message + '\n')
    print(message, flush=True)


def read_manifest():
    file = SOURCES/'manifest.json'
    if digest(file) != EXPECTED:
        raise ValueError('Registered source manifest changed')
    manifest = json.loads(file.read_text())
    assert list(map(int, manifest['seeds'])) == list(range(25, 35))
    refs = [manifest['core'], manifest['join']]
    for seed in manifest['seeds'].values():
        end = 0
        for part in seed['parts']:
            assert part['lo'] == end < part['hi']
            end = part['hi']
        assert end == 71
        refs.extend(seed['parts'])
        refs.append(seed['final'])
    assert len(refs) == 168
    for ref in refs:
        assert re.fullmatch('[A-Za-z][A-Za-z0-9]*',ref['stem'])
        source = SOURCES / (ref['stem']+'.lean')
        if digest(source) != ref['sha256']:
            raise ValueError('Source digest mismatch: '+source.name)
        shutil.copyfile(source, BUILD/source.name)
    return manifest


def successful_json(path):
    if not path.exists():
        return None
    data = json.loads(path.read_text())
    return data if data.get('checker',{}).get('exit') == 0 else None


def prerequisites():
    parts = [(ROOT/f'canonical-parent-{i}-receipt.json') for i in range(4)]
    parents = [successful_json(p) for p in parts]
    inherited = None
    for name in ['inherited-authenticator-side-receipt.json','inherited-authenticator-serial-receipt.json']:
        candidate = successful_json(ROOT/name)
        if candidate:
            inherited=(ROOT/name,candidate)
            break
    if not all(parents) or not inherited:
        return None
    hashes = {}
    for path, rec in zip(parts, parents):
        object_path = PARENTS / (rec['module'].replace('.','/')+'.olean')
        if digest(object_path) != rec['object_sha256']:
            raise ValueError('Canonical object does not match '+str(path))
        hashes[rec['module']]={'receipt':path.name,'receipt_sha256':digest(path),'object_sha256':rec['object_sha256']}
    path, item = inherited
    assert item['source_sha256']=='4e420bba41ffc8ff898d75b7e65479129c5b3cb9f91940dacf7c370c9414a16d'
    assert digest(CORE/'Owner36InheritedAuthenticator.olean')==item['object_sha256']
    hashes['Owner36InheritedAuthenticator']={'receipt':path.name,'receipt_sha256':digest(path),'object_sha256':item['object_sha256']}
    orbit = ROOT.parent/'partition-prime/native-queue/011-owner-orbit-fold.json'
    proof=json.loads(orbit.read_text())['modules'][0]
    assert proof['checker']['exit']==0 and proof['object_sha256']==digest(CORE/'Owner36OrbitFold.olean')
    hashes['Owner36OrbitFold']={'receipt':str(orbit.relative_to(ROOT.parent)),'receipt_sha256':digest(orbit),'object_sha256':proof['object_sha256']}
    return hashes


@contextmanager
def lane(role, watcher):
    file = CACHE/('side.lock' if role=='secondary' else 'authentic.lock')
    with file.open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if role=='primary' and watcher:
            os.kill(watcher,signal.SIGSTOP)
        try:
            if role=='primary' and watcher:
                while any(p==str(watcher) and not s.startswith('Z') and n in ('lean','leanchecker')
                           for p,s,n in (l.split(None,2) for l in subprocess.check_output(
                               ['ps','-eo','ppid=,stat=,comm='],text=True).splitlines())):
                    time.sleep(.25)
            yield
        finally:
            if role=='primary' and watcher:
                os.kill(watcher, signal.SIGCONT)


def run(argv, stem, stage, role):
    start=time.monotonic()
    floor=2_550_000_000 if role=='secondary' else 1_500_000_000
    peak=peak_anon=peak_mapped=0
    minimum=available()
    stop=None
    with (BUILD/(stem+'.'+stage+'.out')).open('w+') as out, (BUILD/(stem+'.'+stage+'.err')).open('w+') as err:
        args=['nice','-n','7',*argv] if role=='secondary' else argv
        proc=subprocess.Popen(args,cwd=BUILD,env=ENV,stdout=out,stderr=err)
        while proc.poll() is None:
            try:
                mem={}
                for l in Path('/proc',str(proc.pid),'status').read_text().splitlines():
                    k,_,v=l.partition(':')
                    if k in ('VmRSS','RssAnon','RssShmem','RssFile'):
                        mem[k]=int(v.split()[0])*1024
                peak=max(peak,mem.get('VmRSS',0))
                peak_anon=max(peak_anon,mem.get('RssAnon',0))
                peak_mapped=max(peak_mapped,mem.get('RssShmem',0)+mem.get('RssFile',0))
            except FileNotFoundError:
                pass
            minimum=min(minimum,available())
            if minimum<floor and stop is None:
                stop=minimum
                proc.terminate()
            time.sleep(.2)
        out.seek(0);err.seek(0)
        return {'argv':args,'exit':proc.returncode,'seconds':round(time.monotonic()-start,3),
                'max_rss_bytes':peak,'max_anonymous_bytes':peak_anon,'max_mapped_bytes':peak_mapped,
                'minimum_host_available_bytes':minimum,'physical_floor_bytes':floor,'guard_trigger':stop,
                'stdout':out.read().splitlines(),'stderr':err.read().splitlines()}


def direct_imports(source):
    modules=re.findall(r'^import ([A-Za-z0-9_.]+)$',source.read_text(),re.M)
    result={}
    for name in modules:
        rel=name.replace('.','/')+'.olean'
        obj=next((p/rel for p in SEARCH if (p/rel).is_file()),None)
        if obj is None:
            raise ValueError('Missing dependency object '+name)
        result[name]=digest(obj)
    return result


def check(ref,role,watcher):
    name=ref['stem']
    source=BUILD/(name+'.lean')
    if digest(source)!=ref['sha256']:
        raise ValueError('Changed staged bytes: '+name)
    imports=direct_imports(source)
    state=BUILD/(name+'.verified.json')
    obj=BUILD/(name+'.olean')
    if state.is_file() and obj.is_file():
        previous=json.loads(state.read_text())
        if previous['source_sha256']==ref['sha256'] and previous['imports']==imports and previous['object_sha256']==digest(obj):
            return True
    with lane(role,watcher):
        if role=='secondary' and available()<2_950_000_000:
            return False
        result={'module':name,'source_sha256':ref['sha256'],'imports':imports,'role':role}
        for stage,args in [('compile',[str(TOOL/'lean'),'-j1','-M','5800','-DElab.async=false',
                                        '-DwarningAsError=true','-o',obj.name,source.name]),
                           ('checker',[str(TOOL/'leanchecker'),name])]:
            result[stage]=run(args,name,stage,role)
            if result[stage]['exit']!=0:
                break
        if result.get('checker',{}).get('exit')==0:
            result['object_sha256']=digest(obj)
            assert not any('sorryAx' in t for t in result['compile']['stdout'])
            write_json(state,result)
        append_evidence('receipts.jsonl',json.dumps(result,separators=(',',':'))+'\n')
        if 'object_sha256' in result:
            progress(f"{name} compiler {result['compile']['seconds']}s checker {result['checker']['seconds']}s")
            return True
        if role=='secondary' and any(result.get(k,{}).get('guard_trigger') for k in ('compile','checker')):
            progress(name+' deferred by secondary physical floor')
            return False
        raise RuntimeError(name+' failed; see registered-replay/receipts.jsonl')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--watcher',type=int)
    parser.add_argument('--stage-only',action='store_true')
    opts=parser.parse_args()
    EVIDENCE.mkdir(exist_ok=True)
    BUILD.mkdir(exist_ok=True)
    evidence_backup=BUILD/'evidence'
    evidence_backup.mkdir(exist_ok=True)
    for item in ['progress.txt','receipts.jsonl']:
        if (EVIDENCE/item).exists() and not (evidence_backup/item).exists():
            shutil.copyfile(EVIDENCE/item,evidence_backup/item)
    manifest=read_manifest()
    if opts.stage_only:
        print('168 immutable module sources validated and staged')
        return
    progress('Waiting for the original canonical parent chain and full lookup authenticator')
    while (pre:=prerequisites()) is None:
        time.sleep(5)
    version=subprocess.check_output([str(TOOL/'lean'),'--version'],text=True).strip()
    write_json(EVIDENCE/'environment.json',{'source_manifest_sha256':EXPECTED,'pinned_lean':version,
        'mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474','cwd':str(BUILD),
        'LEAN_PATH':ENV['LEAN_PATH'],'initial_objects':pre})
    check(manifest['core'],'primary',opts.watcher)
    first=manifest['seeds']['25']
    pilot=min(first['parts'],key=lambda r:r['nodes'])
    check(pilot,'primary',opts.watcher)
    progress('First seed-25 block independently replayed')
    for ref in first['parts']:
        check(ref,'primary',opts.watcher)
    check(first['final'],'primary',opts.watcher)
    progress('All 71 offsets of seed 25 and their joined registered proof replayed')
    for i in range(26,35):
        group=manifest['seeds'][str(i)]
        postponed=[]
        with ThreadPoolExecutor(1) as pool:
            part=iter(group['parts'])
            for primary in part:
                secondary=next(part,None)
                job=pool.submit(check,secondary,'secondary',opts.watcher) if secondary else None
                check(primary,'primary',opts.watcher)
                if job is not None and not job.result():
                    postponed.append(secondary)
        for ref in postponed:
            check(ref,'primary',opts.watcher)
        check(group['final'],'primary',opts.watcher)
    check(manifest['join'],'primary',opts.watcher)
    progress('Final registered OMA.solution independently replayed')


if __name__=='__main__':
    main()
