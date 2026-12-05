"""Exercise every fixed-choice case and compare small instances with direct enumeration."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import random
import subprocess

def regression(binary):
    rng=random.Random(131982)
    yes=no=0
    for case in range(800):
        n=rng.randrange(4,30);k=rng.randrange(0,8)
        rows={}
        for p in [3,5,7,11,13,17,313195711516578281][:rng.randrange(1,8)]:
            labels=[rng.randrange(2,8) for _ in range(n)]
            groups=sorted(([i for i,x in enumerate(labels) if x==v] for v in set(labels)),key=lambda g:(-len(g),g))
            rows[p]=[g for g in groups if len(g)>2]
        fix={p:rng.choice([-2,-1]+([0] if rows.get(p) else [])) for p in [3,5,7]}
        if sum(v>=0 for v in fix.values())>k:continue
        chosen=set();free=k
        for p,index in fix.items():
            if index>=0:chosen.update(rows[p][index]);free-=1
        rest=[g for p,g in rows.items() if fix.get(p,-2)==-2]
        def brute(index,active,slots):
            if len(active)<=2*slots:return True
            if slots==0 or index==len(rest):return False
            if brute(index+1,active,slots):return True
            return any(brute(index+1,active.difference(g),slots-1) for g in rest[index])
        answer=brute(0,set(range(n))-chosen,free)
        lines=[f'{n} 2 {len(rows)}']
        for p,groups in rows.items():
            lines.append(f'{p} {len(groups)}')
            lines.extend(' '.join(map(str,[len(g),*g])) for g in groups)
        run=subprocess.run([str(binary),str(k),*(str(fix[p]) for p in (3,5,7))],input=('\n'.join(lines)+'\n').encode(),capture_output=True,check=True)
        values=list(map(int,run.stdout.split()))
        assert not run.stderr and len(values)==9 and bool(values[3])==answer,(case,values,answer)
        if answer:yes+=1
        else:no+=1
    assert yes and no
    return dict(seed=131982,attempts=800,positive=yes,negative=no)

def search(binary,folder,output,shard,total):
    assert 0<=shard<total
    matrix=[(folder/f'three-hit-{s}.txt').read_bytes() for s in ['even','odd']]
    hashes=[sha256(s).hexdigest() for s in matrix]
    expected=['07db402d200b7d3e4f975f87ca9ff1515122bb2b','11a425484fc9221794c18d990ae7e754b9670ab3']
    from hashlib import sha1
    assert [sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest() for s in matrix]==expected
    source=sha256((folder/'TwoStage.cpp').read_bytes()).hexdigest()
    output.mkdir(exist_ok=True,parents=True)
    cases=list(product(range(2),range(-1,3),range(-1,5),range(-1,7)))
    cases.sort(key=lambda x:(sum(j<0 for j in x[1:]),sum(x[1:]),x))
    def run(c):
        side,t,v,sv=c
        dest=output/('_'.join(map(str,c))+'.json')
        if dest.exists():
            packet=json.loads(dest.read_text())
            assert packet['matrix_sha256']==hashes[side] and packet['source_sha256']==source
            return packet
        a=subprocess.run([str(binary),'35',str(t),str(v),str(sv)],input=matrix[side],capture_output=True,check=True)
        k,t2,v2,ok,coarse_nodes,coarse_cuts,refined,fine_nodes,fine_cuts=map(int,a.stdout.split())
        assert (k,t2,v2)==(35,t,v) and ok in (0,1) and not a.stderr
        packet=dict(parity=side,three=t,five=v,seven=sv,budget=35,unrestricted=True,fallback_capacity=2,
              feasible=bool(ok),coarse_nodes=coarse_nodes,coarse_cuts=coarse_cuts,refined_leaves=refined,
              fine_nodes=fine_nodes,fine_cuts=fine_cuts,matrix_sha256=hashes[side],source_sha256=source)
        temp=dest.with_suffix('.tmp')
        temp.write_text(json.dumps(packet)+'\n');temp.replace(dest)
        return packet
    with ThreadPoolExecutor(2) as pool:
        for row in pool.map(run,cases[shard::total]):
            print(json.dumps(row,separators=(',',':')),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('binary',type=Path);ap.add_argument('--test',action='store_true')
    ap.add_argument('--folder',type=Path,default=Path(__file__).resolve().parent)
    ap.add_argument('--output',type=Path);ap.add_argument('--shard',type=int,default=0);ap.add_argument('--total',type=int,default=1)
    a=ap.parse_args();binary=a.binary.resolve()
    if a.test:print(json.dumps(regression(binary)))
    if a.output:search(binary,a.folder,a.output,a.shard,a.total)
