"""Partition one immutable decision tree and replay fixed-round kernel terminal conditions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import subprocess

def extent(data, i):
    n=1;j=i
    while n:
        x=data[j];j+=1
        if x==255:n-=1
        else:
            assert x<218
            n+=1
    return j

def run_compactor(exe,units,raw,out,rounds,limit,workers):
    u=units.read_text();source=raw.read_bytes(); assert extent(source,0)==len(source)
    work=out.parent/(out.name+'.segments');work.mkdir(exist_ok=True)
    jobs=[]
    def go(i,j,fill,depth):
        if depth==0 or source[i]==255:
            n=len(jobs);a=work/f'{n}.units';b=work/f'{n}.in';c=work/f'{n}.out';a.write_text(fill);b.write_bytes(source[i:j]);jobs.append((a,b,c));return ('part',n)
        v=source[i];k=extent(source,i+1)
        return ('br',v,go(i+1,k,fill+f'{v} 1\n',depth-1),go(k,j,fill+f'{v} -1\n',depth-1))
    shape=go(0,len(source),u,(workers-1).bit_length())
    def kernel(job):
        a,b,c=job
        p=subprocess.run([str(exe.resolve()),str(a),str(b),str(c),str(limit),*map(str,rounds)],capture_output=True,text=True)
        if p.returncode:raise ValueError(f'{c}: {p.stdout} {p.stderr}')
        return p.stdout.strip()
    pool=ThreadPoolExecutor(workers)
    try:logs=list(pool.map(kernel,jobs))
    finally:pool.shutdown()
    def join(t):
        if t[0]=='part':return jobs[t[1]][2].read_bytes()
        return bytes([t[1]])+join(t[2])+join(t[3])
    compressed=join(shape);assert extent(compressed,0)==len(compressed)
    out.write_bytes(compressed)
    return dict(raw_sha256=hashlib.sha256(source).hexdigest(),compressed_sha256=hashlib.sha256(compressed).hexdigest(),raw_entries=len(source),compact_entries=len(compressed),lanes=(len(compressed)+1)//2,logs=logs,rounds=rounds,subtree_limit=limit)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('checker',type=Path);p.add_argument('units',type=Path);p.add_argument('raw',type=Path);p.add_argument('out',type=Path);p.add_argument('--rounds',type=int,nargs='+',required=True);p.add_argument('--subtree-limit',type=int,default=127);p.add_argument('--workers',type=int,default=4);a=p.parse_args()
    try:print(json.dumps(run_compactor(a.checker,a.units,a.raw,a.out,a.rounds,a.subtree_limit,a.workers),indent=2))
    except ValueError as e:p.exit(1,str(e))
