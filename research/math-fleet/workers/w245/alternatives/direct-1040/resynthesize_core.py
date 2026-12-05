"""Re-solve successively trimmed W245 H2 auxiliary geometric cores in anonymous memory."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path
import gzip, hashlib, json, os, re, subprocess, sys, time

DRIVER = """
import contextlib,os,sys
from pathlib import Path
import build_h2
output=Path(sys.argv[1])
handle=Path('/proc/self/fd/'+os.environ['W245_OUT'])
write=Path.write_bytes
Path.write_bytes=lambda p,b:write(handle if p==output else p,b)
build_h2.tempfile.TemporaryDirectory=lambda **kwargs:contextlib.nullcontext('.')
build_h2.main()
"""

def solve(data,seed,style):
    with ExitStack() as st:
        parent=os.memfd_create('h2-1040-core')
        final=os.memfd_create('h2-1040-child')
        for fd in (parent,final): st.callback(os.close,fd)
        Path('/proc/self/fd/'+str(parent)).write_bytes(data)
        settings={'classic':'--plain,--stabilizeonly,--no-chrono',
                  'focus':'--plain,--no-stabilize,--no-chrono',
                  'normal':'--seed='+str(seed)}
        cmd=[sys.executable,'-c',DRIVER,'aux-proof.lrat.gz','--ram-trace','--cadical','./cadical',
             '--lrat-check','./lrat-check','--replay','replay_w93.py','--seed',str(seed),'--core',
             '/proc/self/fd/'+str(parent),'--options='+settings[style]]
        proc=subprocess.run(cmd,pass_fds=(parent,final),env=dict(os.environ,W245_OUT=str(final)),
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
        s=proc.stdout.decode()
        if proc.returncode or '\nc VERIFIED\n' not in s:
            print('trial failed',seed,style,s[-220:],flush=True)
            return None
        m=re.search(r' rows (\d+) hints (\d+) geom (\d+) sha256 (\w+)',s)
        rows,hints,geom=map(int,m.groups()[:3])
        result=Path('/proc/self/fd/'+str(final)).read_bytes()
        assert hashlib.sha256(gzip.decompress(result)).hexdigest()==m.group(4)
        print('trial',seed,style,'rows',rows,'hints',hints,'geom',geom,flush=True)
        return (rows*10+hints,rows,hints,geom,m.group(4),result)

def initial(path):
    data=path.read_bytes();base=35751;rows=hints=0;g=set()
    for b in gzip.decompress(data).splitlines():
        a=list(map(int,b.split()));ix=a.index(0);rows+=1;hints+=len(a)-ix-2;g.update(v for v in a[ix+1:-1] if v<=base)
    return rows*10+hints,rows,hints,len(g),hashlib.sha256(gzip.decompress(data)).hexdigest(),data

def main():
    start=min((initial(Path(k)) for k in sys.argv[1:]),key=lambda a:a[0])
    best=start; parent=start; wrote=False
    print('original',start[:5],flush=True)
    for gen in range(8):
        jobs=[(parent[-1],seed,style) for seed,style in [(17+3*gen,'classic'),(61+17*gen,'classic'),(3+23*gen,'focus'),(101+23*gen,'normal')]]
        with ThreadPoolExecutor(max_workers=2) as Pool:
            nxt=[x for x in Pool.map(lambda a:solve(*a),jobs) if x]
        if not nxt:break
        parent=min(nxt,key=lambda x:x[0]);print('generation',gen,parent[:5],flush=True)
        if parent[0]<best[0]:
            best=parent
            tmp=Path('aux-direct-improved.tmp.gz');tmp.write_bytes(parent[-1]);tmp.replace('aux-direct-improved.lrat.gz');wrote=True
        if best[2]<100000: break
    print('final',best[:5],'new',wrote,flush=True)
if __name__=='__main__':main()
