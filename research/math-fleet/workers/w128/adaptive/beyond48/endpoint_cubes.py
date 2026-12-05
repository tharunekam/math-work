"""Find integer-replayable dual proofs excluding 24 when either endpoint bit is off.

Each independent cube fixes the first missing index (0 or 1) and a short common
set of further bit positions. Completed files are atomic. --join replays all cubes.
"""
from collections import Counter
from pathlib import Path
from itertools import product
import argparse, gzip, hashlib, json, os, sys, time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from warm import Solver
from bench import prepare

POSITIONS=[7,18,30,39,11]
ROWS=prepare(45,'verified32')
BANK={4:3,12:8,18:11,24:14,30:18,32:18}
RHS=24

def verify(node,yes,no,exceptions=()):
    if node[0]=="e":
        assert node[1] in range(len(exceptions)) and yes & exceptions[node[1]] == exceptions[node[1]]
        return Counter(exceptions=1)
    if node[0]=='s':
        _,i,on,off=node
        assert isinstance(i,int) and 0<=i<45 and not ((yes|no)>>i&1)
        a=verify(on,yes|1<<i,no,exceptions);a.update(verify(off,yes,no|1<<i,exceptions));a['splits']+=1
        return a
    if node[0]=='c': den=0;routes=[(node[1],1)]
    else:
        assert node[0]=='l';_,den,routes=node
    coeff=[0]*45;cost=0
    assert isinstance(den,int) and den>=0
    for ix,c in routes:
        assert isinstance(ix,int) and 0<=ix<len(ROWS) and isinstance(c,int) and c>0
        mask,w,q,a,d=ROWS[ix]
        assert w in BANK and BANK[w]==w-q and a>=0 and d>0 and a+(w-1)*d<45
        cost+=c*(w-q)
        for j in range(a,a+w*d,d):coeff[j]+=c
    cost+=sum(max(0,den-c) for i,c in enumerate(coeff) if not no>>i&1)
    cost-=sum(max(0,c-den) for i,c in enumerate(coeff) if yes>>i&1)
    assert cost<RHS*den
    return Counter(leaves=1,weighted_rows=len(routes))

def main():
    arg=argparse.ArgumentParser();arg.add_argument('--dir',type=Path,default=HERE/'cubes')
    arg.add_argument('--max-nodes',type=int,default=120000);arg.add_argument('--join',action='store_true')
    arg.add_argument('--last',type=int,default=64);arg.add_argument('--first',type=int,default=0)
    args=arg.parse_args();args.dir.mkdir(exist_ok=True)
    info={};total=Counter()
    for cube_id in range(args.first,args.last):
        missing=cube_id//32;bits=cube_id%32
        fixed=[(0,0)] if missing==0 else [(0,1),(1,0)]
        fixed.extend((x,(bits>>j)&1) for j,x in enumerate(POSITIONS))
        yes=sum(1<<i for i,v in fixed if v);no=sum(1<<i for i,v in fixed if not v)
        path=args.dir/f'cube-{cube_id:02d}.json.gz'
        if path.exists():
            data=json.loads(gzip.decompress(path.read_bytes()));assert data['fixed']==[list(x) for x in fixed]
        elif args.join:raise RuntimeError(f'missing cube {cube_id}')
        else:
            s=Solver(45,23,'verified32',args.max_nodes)
            for i,v in fixed:s.solver.changeColBounds(i,v,v)
            started=time.monotonic();tree=s.visit(yes,no)
            data={'cube':cube_id,'fixed':fixed,'tree':tree,'nodes':s.stats['nodes'],'elapsed':round(time.monotonic()-started,3)}
            raw=json.dumps(data,separators=(',',':')).encode()
            payload=gzip.compress(raw,compresslevel=6,mtime=0)
            temp=path.with_suffix('.tmp');temp.write_bytes(payload);temp.replace(path)
        counts=verify(data['tree'],yes,no);total.update(counts)
        info[cube_id]=dict(counts,sha256=hashlib.sha256(path.read_bytes()).hexdigest())
        print(cube_id,data['nodes'],data['elapsed'],dict(counts),flush=True)
    summary={'interval':45,'cap':23,'condition':'The first bit is false or the second bit is false.',
      'certification':'Every leaf checked by exact integer arithmetic. Lean kernel replay is a separate step.',
      'bank':BANK,'positions':POSITIONS,'completed':len(info),'stats':dict(total),'cubes':info}
    if args.first==0 and args.last==64:
        (args.dir/'complete.json').write_text(json.dumps(summary,indent=2)+'\n')
if __name__=='__main__':main()
