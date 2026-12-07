"""Enumerate legal arithmetic-progression branches on the pure 183-cell interval."""
from pathlib import Path
import json, argparse, struct, hashlib, time
def make(n,seed,cap):
    cells=tuple(range(n));bits=[1<<x for x in cells];full=(1<<n)-1
    pair=[[0]*n for _ in cells]
    for a in cells:
        for b in range(a+1,n):
            m=(bits[2*b-a] if 2*b-a<n else 0)|(bits[2*a-b] if 2*a>=b else 0)|(bits[(a+b)//2] if (a+b)%2==0 else 0)
            pair[a][b]=pair[b][a]=m
    edges=[(a+n*(d-1),sum(bits[a+t*d] for t in range(17))) for d in range(1,(n-1)//16+1) for a in range(n-16*d)]
    red=blue=0;rs=()
    for x in seed:
        assert 0<=x<n and (red|blue)&bits[x]==0
        for y in rs:blue|=pair[x][y]
        red|=bits[x];rs=rs+(x,)
    proof=[];dead=forced=0;depth=0
    def visit(r,b,prior,level):
        nonlocal dead,forced,depth
        if len(proof)>=cap:raise OverflowError
        depth=max(level,depth);choice=None;size=18
        for word,e in edges:
            if e&r: continue
            rem=e&~b; k=rem.bit_count()
            if k<size:
                size=k;choice=word,rem
                if k==0:break
        if choice is None:raise AssertionError(('model',prior))
        word,rem=choice;proof.append(word)
        if not rem:dead+=1;return
        if size==1:forced+=1
        while rem:
            bb=rem&-rem;x=bb.bit_length()-1;nb=b
            for y in prior:nb|=pair[x][y]
            visit(r|bb,nb,prior+(x,),level+1)
            b|=bb;rem-=bb
    visit(red,blue,rs,1)
    return proof,{'nodes':len(proof),'conflicts':dead,'forced':forced,'height':depth}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('records',type=Path);ap.add_argument('out',type=Path);ap.add_argument('--cap',type=int,default=800000);args=ap.parse_args()
    raw=json.loads(args.records.read_bytes());n=raw['size'];args.out.mkdir(exist_ok=True,parents=True); all=[]
    for c in raw['minimal_unsat']:
        t=time.monotonic();seed=[x-1 for x in c['seed']];words,stats=make(n,seed,args.cap)
        b=struct.pack('<'+'H'*len(words),*words);f=args.out/('shape'+str(c['mask'])+'.u16');f.write_bytes(b)
        row={'mask':c['mask'],'seed':seed,'seconds':time.monotonic()-t,'raw_sha256':hashlib.sha256(b).hexdigest(),**stats};all.append(row)
        print(row,flush=True)
    (args.out/'all.json').write_text(json.dumps(all,indent=2)+'\n')
