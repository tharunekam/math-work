from fractions import Fraction
from pathlib import Path
from functools import lru_cache
import sys

def load(r):
    rows=[]; seen=set(); W=44 if r<=12 else 40
    for line in Path(f'flex{W}-{r}.txt').read_text().splitlines():
        k,*flat=map(int,line.split()); e=tuple(zip(flat[::2],flat[1::2])); assert len(e)==k
        assert len({a+b for a,b in e})==1
        assert len({abs(a-b) for a,b in e})==k
        assert all((a==-r or 1<=a<=W) and 1<=b<=W and a!=b for a,b in e)
        assert sum((Fraction(1,b-a) for a,b in e),Fraction(0))==0
        key=tuple(sorted(e)); assert key not in seen; seen.add(key)
        rows.append((max(max(a,b) for a,b in e),e))
    return rows

def solve(m,r,rows,limit):
    # Slots 0..m are outgoing (0 denotes -r), m+1..2m incoming, 2m+1 a unique dummy endpoint token.
    n=2*m+2; inc=[0]*n; masks=[]
    for hi,e in rows:
        if hi>m: continue
        masks.append(sum((1<<(0 if a==-r else a)) | (1<<(m+b)) for a,b in e))
    nr=len(masks)
    # No parity pruning: this independently checks unrestricted sink selection.
    masks.extend((1<<a)|(1<<(2*m+1)) for a in range(1,m+1))
    for j,s in enumerate(masks):
        while s:
            bit=s&-s;s-=bit;inc[bit.bit_length()-1]|=1<<j
    @lru_cache(None)
    def conflicts(j):
        s=masks[j]; res=0
        while s:
            bit=s&-s;s-=bit;res|=inc[bit.bit_length()-1]
        return res
    nodes=0; dead=set(); stack=[]
    class Limit(Exception):pass
    def dfs(left,avail):
        nonlocal nodes
        nodes+=1
        if nodes>limit:raise Limit
        if not left:return True
        if left in dead:return False
        s=left; best=None; bc=len(masks)+1
        while s:
            bit=s&-s;s-=bit; c=avail&inc[bit.bit_length()-1]; nc=c.bit_count()
            if nc<bc:bc=nc;best=c
            if bc==0:break
        while best:
            bit=best&-best;best-=bit;j=bit.bit_length()-1
            assert masks[j]&left==masks[j]
            stack.append(j)
            if dfs(left^masks[j],avail&~conflicts(j)):return True
            stack.pop()
        dead.add(left);return False
    try: status='COVER' if dfs((1<<n)-1,(1<<len(masks))-1) else 'EXHAUSTED'
    except Limit:status='LIMIT'
    print(f'M={m} r={r} rows={nr} nodes={nodes} memo={len(dead)} status={status}',flush=True)
    if status=='COVER':print(stack,flush=True)

if __name__=='__main__':
    maxm=int(sys.argv[1]);rs=list(map(int,sys.argv[2:])) or range(13)
    for r in rs:
        rows=load(r)
        for m in range(r+1,maxm+1):solve(m,r,rows,100000)
