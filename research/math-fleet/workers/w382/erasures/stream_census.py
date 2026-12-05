"""Resume a complete 45-site census with bounded memory and checksum every integer certificate block."""
import argparse
from collections import Counter
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import struct
import subprocess
import time
from verify import all_rows, verify_tree
from whole_halves import CATALOGUES, digest

BLOCK=8192

def read_exact(stream,n):
    parts=[]
    while n:
        chunk=stream.read(n)
        if not chunk:raise EOFError('catalogue ended before the declared last profile')
        parts.append(chunk)
        n-=len(chunk)
    return b''.join(parts)

def compute(mask_data,population,solver,rows,keep):
    expected=[m[0] for m in struct.iter_unpack('<Q',mask_data)]
    listing=os.memfd_create('half-input')
    counts_file=os.memfd_create('half-metrics')
    output=io.BytesIO()
    raw_hash=hashlib.sha256()
    start=time.monotonic()
    try:
        with os.fdopen(listing,'w',closefd=False) as f:
            f.writelines(str(w)+'\n' for w in expected)
        os.lseek(listing,0,0)
        command=[str(solver.resolve()),str(population),'/dev/stdin','/dev/stdout',f'/proc/self/fd/{counts_file}']
        with subprocess.Popen(command,stdin=listing,stdout=subprocess.PIPE,pass_fds=(counts_file,)) as proc:
            nodes=leaves=seen=largest=0
            try:
                with gzip.GzipFile(filename='',fileobj=output,mode='wb',mtime=0,compresslevel=2) as tape:
                    for line in proc.stdout:
                        m,t=json.loads(line)
                        assert seen<len(expected) and expected[seen]==m and m.bit_count()==population
                        n,l=verify_tree(t,m,40-population,rows)
                        nodes+=n;leaves+=l;largest=max(largest,n);seen+=1
                        raw_hash.update(line);tape.write(line)
            except BaseException:
                proc.kill()
                raise
            assert proc.wait()==0 and seen==len(expected)
        os.lseek(counts_file,0,0)
        numbers=json.loads(os.read(counts_file,65536))
        assert numbers==dict(profiles=seen,nodes=nodes,leaves=leaves,largest=largest)
    finally:
        os.close(listing);os.close(counts_file)
    contents=output.getvalue()
    with gzip.GzipFile(fileobj=io.BytesIO(contents),mode='rb') as tape:
        assert hashlib.file_digest(tape,'sha256').hexdigest()==raw_hash.hexdigest()
    if keep:keep.write_bytes(contents)
    return dict(**numbers, raw_sha256=raw_hash.hexdigest(),gzip_sha256=hashlib.sha256(contents).hexdigest(),
                gzip_bytes=len(contents), seconds=time.monotonic()-start)

def sweep(population,enumerator,solver,dest):
    size,identity=CATALOGUES[population]
    dest.mkdir(parents=True,exist_ok=True)
    rows=all_rows()
    journal=dest/'blocks.jsonl'
    completed={}
    if journal.exists():
        data=journal.read_bytes()
        complete=data[:data.rfind(b'\n')+1]
        if complete!=data:journal.write_bytes(complete)
        for line in complete.splitlines():
            r=json.loads(line)
            assert r['first'] not in completed
            completed[r['first']]=r
    origin=digest(solver)
    enum_hash=digest(enumerator)
    whole=hashlib.sha256()
    last=-1
    counters=Counter()
    with subprocess.Popen([str(enumerator.resolve()),'--catalogue','45',str(population),'/dev/stdout'],stdout=subprocess.PIPE) as catalogue:
        try:
            with journal.open('ab') as log:
                for pos in range(0,size,BLOCK):
                    stop=min(pos+BLOCK,size)
                    data=read_exact(catalogue.stdout,8*(stop-pos))
                    whole.update(data)
                    left=struct.unpack_from('<Q',data)[0]
                    right=struct.unpack_from('<Q',data,len(data)-8)[0]
                    assert last<left<=right and all(a[0]<b[0] for a,b in zip(struct.iter_unpack('<Q',data),struct.iter_unpack('<Q',data[8:])))
                    last=right
                    block_hash=hashlib.sha256(data).hexdigest()
                    if pos in completed:
                        r=completed[pos]
                        assert r['catalogue_block']==block_hash and r['binary']==origin and r['enumerator']==enum_hash
                    else:
                        r=compute(data,population,solver,rows,(dest/'first-block.jsonl.gz') if pos==0 else None)
                        r.update(first=pos, stop=stop, catalogue_block=block_hash, binary=origin, enumerator=enum_hash)
                        log.write((json.dumps(r,separators=(',',':'))+'\n').encode());log.flush();os.fsync(log.fileno())
                    assert r['stop']==stop and r['profiles']==stop-pos
                    for k in ('profiles','nodes','leaves','gzip_bytes'):counters[k]+=r[k]
                    if pos//BLOCK%16==15:print('verified',stop,'of',size,'leaves',counters['leaves'],flush=True)
            assert catalogue.stdout.read(1)==b'' and catalogue.wait()==0
        except BaseException:
            catalogue.kill()
            raise
    assert whole.hexdigest()==identity and counters['profiles']==size
    result=dict(population=population,suffix_bound=40-population,catalogue_sha256=identity,counters=counters,
                journal_sha256=digest(journal),binary=origin,enumerator=enum_hash,
                checker=digest(Path(__file__).parent/'verify.py'),source=digest(Path(__file__)),
                full_hosted_traces='w382-whole-halves.yml',formal_replay='pending')
    (dest/'complete.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('population',type=int,choices=CATALOGUES)
    for field in ('enumerator','solver','dest'):p.add_argument(field,type=Path)
    a=p.parse_args()
    sweep(a.population,a.enumerator,a.solver,a.dest)
