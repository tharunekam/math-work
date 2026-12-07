"""Check the 45-site extremal cover by the standard sequential cardinality circuit."""
from pathlib import Path
import sys,subprocess
root=Path(__file__).resolve().parent
def formula(n,k,words):
    clauses=[];last=n
    prev=[True]+[False]*k
    def add(xs):
        if True in [v for v in xs if type(v) is bool]:return
        out=[v for v in xs if type(v) is not bool]
        if not any(-v in out for v in out):clauses.append(out)
    def neg(x):return not x if type(x) is bool else -x
    for i in range(1,n+1):
        now=[True]
        for j in range(1,k+1):
            if j>i:now.append(False);continue
            last+=1;z=last;a=prev[j];b=prev[j-1]
            add([neg(a),z]);add([-i,neg(b),z]);add([-z,a,i]);add([-z,a,b])
            now.append(z)
        prev=now
    add([prev[k]])
    for d in range(1,1+n//3):
        for a in range(n-3*d):add([-(a+1+j*d) for j in range(4)])
    for w in words:add([-(i+1) for i in range(n) if w>>i&1])
    return last,clauses
if __name__=='__main__':
    name='direct24';folder=root/name;folder.mkdir(exist_ok=True)
    v,c=formula(45,24,(31804531573431,32608170874599))
    (folder/'cover.cnf').write_text(f'p cnf {v} {len(c)}\n'+''.join(' '.join(map(str,x))+' 0\n' for x in c))
    cmd=[str(root.parent/'toolchain/lean-4.33.1-linux/bin/cadical'),'-t','360','--lrat','cover.cnf','proof.bin']
    with (folder/'cadical.log').open('w') as log:r=subprocess.run(cmd,cwd=folder,stdout=log,stderr=subprocess.STDOUT)
    print(r.returncode,(folder/'proof.bin').stat().st_size)
