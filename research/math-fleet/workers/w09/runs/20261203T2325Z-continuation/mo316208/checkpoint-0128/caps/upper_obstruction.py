"""Independent all-width symbolic-cap bounded-jump checker for the reflected packet."""
import argparse
from collections import defaultdict, deque
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import gcd,isqrt,lcm
from pathlib import Path
from time import monotonic
from boundary import PACKET


def enumerate_patterns(denominators):
    """Signed, distinct denominators with zero reciprocal sum, up to negation."""
    largest=denominators[-1]
    ds=list(denominators)
    for p in range(2,largest+1):
        if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
        h=p
        while h*p<=largest:h*=p
        while h>1:
            highest=[d for d in ds if not d%h]
            if len(highest)>1:break
            if highest:ds.remove(highest[0])
            h//=p
    M=lcm(*ds)
    def half(xs):
        for a in product((0,1,-1),repeat=len(xs)):
            yield sum((M//d)*s for d,s in zip(xs,a)),tuple(d*s for d,s in zip(xs,a) if s)
    m=len(ds)//2;first=defaultdict(list)
    for z,p in half(ds[:m]):first[z].append(p)
    allzero=[]
    for z,p in half(ds[m:]):
        for a in first.get(-z,[]):
            b=a+p
            if b and b[-1]>0:allzero.append(b)
    # Every nonminimal relation splits into two disjoint conformal relations.
    accepted=[];patterns=[]
    for p in sorted(allzero,key=lambda x:(len(x),x)):
        mask=sum(1<<(2*abs(d)+(d<0)) for d in p)
        if any(mask&m==m for m in accepted):continue
        accepted.extend((mask,sum(1<<(2*abs(d)+(d>0)) for d in p)));patterns.append(p)
    return len(allzero),patterns


def run(radius,odd_bound,window,limit):
    start=monotonic();slots=set();total={}
    for k,D,ds in [('even',1,list(range(1,radius+1))),('odd',2,list(range(1,odd_bound+1,2)))]:
        nz,lib=enumerate_patterns(ds);total[k]={'nonempty_up_to_orientation':nz,'conformally_minimal_up_to_orientation':len(lib)}
        for p in lib:
            R=p[-1]
            for s in [1,-1]:
                slots.add(sum((1<<(2*((R+s*d)//D)))+(2<<(2*((R-s*d)//D))) for d in p))
    masks=sorted(slots);B=max(m.bit_length() for m in masks)
    hits=[sum(1<<i for i,t in enumerate(masks) if t>>b&1) for b in range(B)]
    bybyte=[]
    for i in range(0,B,8):
        a=[0]*256
        for v in range(1,256):
            ix=i+(v&-v).bit_length()-1;a[v]=a[v&(v-1)]|(hits[ix] if ix<B else 0)
        bybyte.append(a)
    allbits=(1<<len(masks))-1
    @lru_cache(maxsize=100000)
    def fits(mask):
        ts=allbits
        for lut in bybyte:
            if not mask or not ts:break
            ts&=~lut[mask&255];mask>>=8
        return ts
    def can_finish(M,p,spent):
        shifted=[];dummy_used=spent
        for b in range(min(window,M.bit_length())):
            if b%2==0:shifted.append(fits(M>>b))
            if M>>b&1:continue
            if any(ids&hits[b-2*i] for i,ids in enumerate(shifted)):continue
            if b%2 or dummy_used or (p+b//2)%2!=1:return False
            dummy_used=True
        return True
    # In coordinates r=C+5-v, the frozen slots on the flexible side are independent of C.
    M=0
    for j in range(4):
        for a,b in PACKET:
            for z,k in [(a,0),(b,1)]:
                r=5-8*j+z
                if r>=0:M|=1<<(2*r+k)
    assert M==162150213012355070
    st=(M,0,False);q=deque([st]);seen={st};empty=False;status='CLOSED'
    while q:
        if len(seen)>=limit:status='LIMIT';break
        M,p,spent=q.popleft();first=int(bool(M&1));ts=fits(M)&hits[first]
        choices=[]
        while ts:
            l=ts&-ts;ts-=l;choices.append((masks[l.bit_length()-1],spent))
        if not spent and first==0 and p%2:choices.append((1,True))
        for t,u in choices:
            N=M|t;r=p
            while N&3==3:N>>=2;r^=1
            if not N:empty=True;status='EMPTY';q.clear();break
            v=(N,r,u)
            if v not in seen and can_finish(*v):seen.add(v);q.append(v)
    digest=sha256(''.join(f'{m},{p},{int(t)}\n' for m,p,t in sorted(seen)).encode()).hexdigest()
    return dict(even_jump_bound=2*radius,odd_jump_bound=odd_bound,window_bits=window,patterns=total,oriented_masks=len(masks),status=status,empty_reachable=empty,states=len(seen),state_sha256=digest,seconds=round(monotonic()-start,3))

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--radius',type=int,default=23);a.add_argument('--odd',type=int,default=63);a.add_argument('--window',type=int,default=40);a.add_argument('--limit',type=int,default=400000);a.add_argument('--out');args=a.parse_args()
    row=run(args.radius,args.odd,args.window,args.limit);print(json.dumps(row,indent=2))
    if args.out:Path(args.out).write_text(json.dumps(row,indent=2)+'\n')
