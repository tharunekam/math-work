"""Exact bounded lower transfer using row languages and symbolic physical seam joins."""
from functools import lru_cache
import hashlib,itertools,json,struct,sys,time,zlib

SHAPES=((0,0,0),(7,1,1),(7,4,4),(1,1,7),(4,4,7))
@lru_cache(None)
def dfa(mask,word,can):
    dst=0
    while mask:
        bit=mask&-mask;mask-=bit
        h,l=divmod(bit.bit_length()-1,8)
        for a,b,c in SHAPES if can else SHAPES[:1]:
            if not(l&a or h&b) and l|a==word:
                dst|=1<<((h|b)+8*c)
    return dst
@lru_cache(None)
def moves(q,can,p,d):
    u,v=d&1,d>>1
    result=set()
    for g in range(8):
        x,y,z=g&1,(g>>1)&1,g>>2
        if u&x or v&y or p&z:continue
        n=dfa(q,g,can)
        if n:result.add(((v|y)+2*(p|z),n,int(not(u|x))))
    return tuple(result)
class Lower:
    def __init__(self):
        self.nodes=[None,None];self.index={};self.lvl=[0,0];self.steps={};self.used=set()
    def node(self,lev,v):
        if not any(v):return 0
        key=(lev,*v)
        n=self.index.get(key)
        if n is None:
            n=len(self.nodes);self.nodes.append(v);self.index[key]=n;self.lvl.append(lev)
        return n
    @lru_cache(None)
    def union(self,s,t):
        if not s or s==t:return t
        if not t:return s
        if s>t:return self.union(t,s)
        return self.node(self.lvl[s],tuple(self.union(x,y) for x,y in zip(self.nodes[s],self.nodes[t])))
    @lru_cache(None)
    def singleton(self,a,b):
        s=1
        for r in range(16,-1,-1):
            ds=[0]*4;ds[((a>>r)&1)+2*((b>>r)&1)]=s;s=self.node(17-r,tuple(ds))
        return s
    @lru_cache(None)
    def post(self,low,hi,q,pre,res,h,cap):
        if not hi or h>cap:return 0
        if hi==1:return int(bool(q&1) and res+h+(0 if low else 5)<=cap)
        lev=self.lvl[hi];out=[0]*4
        for d,child in enumerate(self.nodes[hi]):
            if not child:continue
            l=self.nodes[low][d] if low else 0
            for y,n,gap in moves(q,lev>2,pre&1,d):
                z=self.post(l,child,n,pre>>1,(res+d.bit_count())%5,h+gap,cap)
                if z:out[y]=self.union(out[y],z)
        return self.node(lev,tuple(out))
    def step(self,lo,hi,p,res,b):
        key=(lo,hi,p,res,b)
        if key not in self.steps:self.steps[key]=self.post(lo,hi,1,p,res,0,b)
        return self.steps[key]
    @lru_cache(None)
    def half(self,words,b):
        # Keys are shared prefixes, so reference low<=4 is reused.
        if len(words)==2:
            y=self.singleton(*words)
            return y,y,(-sum(x.bit_count() for x in words))%5
        lo,hi,res=self.half(words[:-1],b)
        p=words[-1];newres=(res+17-p.bit_count())%5
        if not hi:return 0,0,newres
        nxt=self.step(lo,hi,p,res,b)
        low=nxt if b<=4 else self.half(words,4)[1]
        return low,nxt,newres
    @lru_cache(None)
    def mincost(self,lo,hi,res):
        if not hi:return 99
        if hi==1:return res+(0 if lo else 5)
        return min(self.mincost(self.nodes[lo][d] if lo else 0,child,(res+d.bit_count())%5)
                    for d,child in enumerate(self.nodes[hi]) if child)
    @lru_cache(None)
    def seam(self,lo,l,low,r,a,b,res1,res2):
        if not l or not r:return 99
        if l==1:return res1+res2+(0 if lo else 5)+(0 if low else 5)
        ans=99
        for i,s in enumerate(self.nodes[l]):
            if not s:continue
            u=self.nodes[lo][i] if lo else 0
            for j,t in enumerate(self.nodes[r]):
                if not t:continue
                k=((j&1)<<1)+(j>>1)
                if i&k!=(a&1)+2*(b&1):continue
                v=self.nodes[low][j] if low else 0
                ans=min(ans,2-(i|k).bit_count()+self.seam(u,s,v,t,a>>1,b>>1,(res1+i.bit_count())%5,(res2+j.bit_count())%5))
        return ans
    def exclude(self,m,b):
        w=tuple(((m>>i)&1)+2*((m>>(33+i))&1) for i in range(33))
        a,c=w[:18],w[:15:-1];floor=b//2
        L,R=self.half(a,floor),self.half(c,floor)
        la=min(floor+1,self.mincost(*L));rb=min(floor+1,self.mincost(*R))
        if la+rb>b:return 'first'
        L=self.half(a,b-rb)
        if not L[1]:return 'left'
        la=self.mincost(*L);R=self.half(c,b-la)
        if not R[1]:return 'right'
        return 'join' if self.seam(*L[:2],*R[:2],w[16],w[17],L[2],R[2])>b else 'ACCEPT'
    def report(self):
        seen={0,1};todo=list(self.steps.values())+[i for k in self.steps for i in k[:2]]
        while todo:
            n=todo.pop()
            if n in seen:continue
            seen.add(n);todo.extend(self.nodes[n])
        order=sorted(seen);ids={v:i for i,v in enumerate(order)}
        raw=b''.join(struct.pack('<IIII',*(ids[x] for x in self.nodes[n])) for n in order[2:])
        return dict(retained=len(order)-2,total=len(self.nodes)-2,steps=len(self.steps),post=self.post.cache_info().currsize,
            seam=self.seam.cache_info().currsize,raw_node_bytes=len(raw),zlib_node_bytes=len(zlib.compress(raw,9)))
def run(masks,b):
    from collections import Counter
    s=Lower();counts=Counter();t=time.monotonic()
    for i,m in enumerate(masks):
        phase=s.exclude(m,b);counts[phase]+=1
        if phase=='ACCEPT':raise ValueError(hex(m))
        if i%100==99:print('progress',i+1,'nodes',len(s.nodes),'post',s.post.cache_info().currsize,'time',round(time.monotonic()-t,2),flush=True)
    print('COMPLETE',dict(counts),s.report(),round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    run([int(x,16) for x in sys.stdin.read().split()],int(sys.argv[1]))
