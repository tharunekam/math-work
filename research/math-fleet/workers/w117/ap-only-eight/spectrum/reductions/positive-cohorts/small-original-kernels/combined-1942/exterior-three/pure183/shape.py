import json,hashlib,subprocess,time,sys
from pathlib import Path
engine=Path('/workspace/scratch/3a5d334baf73/green17-analytic/runtime/cadical/build/cadical')
root=Path('/home/agent/w117-ext3-2188/shapes');root.mkdir(exist_ok=True)
def arithmetic(n):
    ds=[]
    for length,sgn in [(3,-1),(17,1)]:
        for d in range(1,(n-1)//(length-1)+1):
            for a in range(1,n-(length-1)*d+1):
                ds.append([sgn*(a+t*d) for t in range(length)])
    return ds
def solve(n,seeds,cap=5000):
    assert max(seeds)<=n
    rows=arithmetic(n)+[[x] for x in seeds]
    key=str(n)+'-'+hashlib.sha256(json.dumps(seeds).encode()).hexdigest()[:12]+'-'+str(cap)
    cnf=root/(key+'.cnf');pf=root/(key+'.lrat')
    cnf.write_text('p cnf %d %d\n'%(n,len(rows))+''.join(' '.join(map(str,r))+' 0\n' for r in rows))
    t=time.monotonic()
    p=subprocess.run([str(engine),'--lrat','--no-binary','-c',str(cap),str(cnf),str(pf)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    assert p.returncode in (0,10,20)
    text=p.stdout.decode();line=dict(n=n,seeds=seeds,exit=p.returncode,elapsed=time.monotonic()-t,key=key,
     cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),proof_sha256=hashlib.sha256(pf.read_bytes()).hexdigest())
    if p.returncode==10:
        vals={int(w) for s in text.splitlines() if s.startswith('v ') for w in s[2:].split()};assert all(any(x in vals for x in r) for r in rows);line['red']=[i for i in range(1,n+1) if i in vals]
    if p.returncode!=20:pf.unlink()
    (root/(key+'.json')).write_text(json.dumps(line)+'\n');return line
if __name__=='__main__':
    prefix=[1,2,4,5,10,11,13,14,28,29,31,35,40]
    for n in [40,60,80,100,120,140,160,180,200,220,240,260,278]:
        d=solve(n,prefix);print(n,d['exit'],str(d.get('red',''))[:60],flush=True)
        if d['exit']==20:break
