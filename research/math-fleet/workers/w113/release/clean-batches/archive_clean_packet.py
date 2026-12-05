"""Persist a verified batch on its worker branch, including all original bytes."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import clean_batch as cb

BRANCH='research/math-fleet/w113'
PART_SIZE=32*1024*1024

def call(repo, args, data=None, env=None):
    return subprocess.check_output(['git','-C',str(repo),*args],input=data,env=env)

def archive_blobs(repo, folder, part_size=PART_SIZE):
    entries={}
    def put(path, data):
        cb.need(path not in entries,'archive file collision')
        entries[path]=call(repo,['hash-object','-w','--stdin'],data).decode().strip()
    for path in sorted(folder.rglob('*')):
        cb.need(not path.is_symlink(),'unexpected archive symlink')
        if not path.is_file():continue
        rel=path.relative_to(folder).as_posix()
        cb.need('\n' not in rel and '\t' not in rel,'invalid packet path')
        if path.stat().st_size<=part_size:
            put(rel,path.read_bytes())
            continue
        digest=hashlib.sha256();length=0;pieces=[]
        with path.open('rb') as f:
            while block:=f.read(part_size):
                name=rel+'.part'+str(len(pieces)).zfill(3)
                put(name,block);digest.update(block);length+=len(block)
                pieces.append({'path':name,'bytes':len(block),'sha256':cb.digest(block)})
        put(rel+'.parts.json',(json.dumps({'original_path':rel,'bytes':length,
            'sha256':digest.hexdigest(),'parts':pieces},sort_keys=True,indent=2)+'\n').encode())
    return entries

def existing(repo, head, prefix):
    original=call(repo,['ls-tree','-r','-z',head,'--',prefix])
    result={}
    for line in original.split(b'\0'):
        if not line:continue
        descriptor,rawpath=line.split(b'\t',1);mode,kind,sha=descriptor.split()
        cb.need(mode==b'100644' and kind==b'blob','unexpected historical packet entry')
        path=rawpath.decode()
        cb.need(path.startswith(prefix+'/'),'unexpected existing package prefix')
        result[path[len(prefix)+1:]]=sha.decode()
    return result

def persist(repo, folder, part, fork, remote='origin', *, part_size=PART_SIZE):
    cb.need(cb.PART.fullmatch(part) and cb.SHA.fullmatch(fork),'unregistered package address')
    prefix=cb.WORKER+'/release/clean-batches/verified-packets/'+part+'/'+fork
    entries=archive_blobs(repo,folder,part_size)
    cb.need('READY_FOR_PUBLISH.json' in entries and 'ready-entries.json' in entries,'missing positive package records')
    for attempt in range(8):
        call(repo,['fetch','--quiet','--no-tags','--depth=1',remote,'refs/heads/'+BRANCH])
        head=call(repo,['rev-parse','FETCH_HEAD']).decode().strip()
        known=existing(repo,head,prefix)
        if known:
            cb.need(known==entries,'a different release occupies this exact part and fork')
            return {'commit':head,'path':prefix,'new':False,'blobs':len(entries)}
        with tempfile.TemporaryDirectory() as td:
            env=dict(os.environ,GIT_INDEX_FILE=str(Path(td)/'index'),
                GIT_AUTHOR_NAME='tharunekam',GIT_COMMITTER_NAME='tharunekam',
                GIT_AUTHOR_EMAIL='tharunekam@users.noreply.github.com',GIT_COMMITTER_EMAIL='tharunekam@users.noreply.github.com')
            call(repo,['read-tree',head],env=env)
            update=b''.join(('100644 '+sha+'\t'+prefix+'/'+name+'\n').encode() for name,sha in sorted(entries.items()))
            call(repo,['update-index','--index-info'],update,env)
            tree=call(repo,['write-tree'],env=env).decode().strip()
            commit=call(repo,['commit-tree',tree,'-p',head],('Erdos128: retain both upstream checker passes for '+part+'\n').encode(),env).decode().strip()
            cb.need(existing(repo,commit,prefix)==entries,'stored packet differs from the verified files')
            changed=call(repo,['diff','--no-renames','--name-only','-z',head,commit]).split(b'\0')[:-1]
            cb.need({p.decode() for p in changed}=={prefix+'/'+n for n in entries},'unrelated worker change')
            push=subprocess.run(['git','-C',str(repo),'push','--quiet',remote,commit+':refs/heads/'+BRANCH],capture_output=True)
            current=call(repo,['ls-remote',remote,'refs/heads/'+BRANCH]).decode().split()
            if current and current[0]==commit:
                return {'commit':commit,'path':prefix,'new':True,'blobs':len(entries)}
            if push.returncode and current==[head,'refs/heads/'+BRANCH]:
                raise RuntimeError('worker push failed: '+push.stderr.decode(errors='replace')[-300:])
    raise RuntimeError('worker branch changed during each verified packet write')
