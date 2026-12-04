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
    def post(self,src,q,pre):
        if not src or not src[-1]:return 0
        if src[-1]==1:return int(bool(q&1))
        lev=self.lvl[src[-1]];out=[0]*4
        for d,child in enumerate(self.nodes[src[-1]]):
            if not child:continue
            children=tuple(self.nodes[s][d] if s else 0 for s in src)
            for y,n,cost in moves(q,lev>2,pre&1,d):
                z=self.post(children[:-1] if cost else children,n,pre>>1)
                if z:out[y]=self.union(out[y],z)
        return self.node(lev,tuple(out))
    def step(self,src,pre):
        key=(src,pre)
        if key not in self.steps:
            self.steps[key]=self.post(src,1,pre);self.used.add((self.steps[key],src[-1]))
        return self.steps[key]
    @lru_cache(None)
    def half(self,words,b):
        v=(self.singleton(*words[:2]),)*(b+1)
        for x in words[2:]:
            if not v[-1]:break
            v=tuple(self.step(v[:i+1],x) for i in range(b+1))
        return v
    @lru_cache(None)
    def seam(self,l,r,base0,base1):
        if not l or not r:return 99
        if l==1:return 0
        ans=99
        for i,a in enumerate(self.nodes[l]):
            if not a:continue
            for j,b in enumerate(self.nodes[r]):
                if not b:continue
                k=((j&1)<<1)+(j>>1)
                if (i&k)!=(base0&1)+2*(base1&1):continue
                ans=min(ans,2-(i|k).bit_count()+self.seam(a,b,base0>>1,base1>>1))
        return ans
    def exclude(self,mask,b):
        w=tuple(((mask>>i)&1)+2*((mask>>(33+i))&1) for i in range(33))
        left,right=w[:18],w[:15:-1]
        first=lambda v:next((i for i,a in enumerate(v) if a),len(v))
        la=first(self.half(left,b//2));rb=first(self.half(right,b//2))
        if la+rb>b:return 'first'
        L=self.half(left,b-rb);la=first(L)
        if la+rb>b:return 'left'
        R=self.half(right,b-la);rb=first(R)
        if la+rb>b:return 'right'
        for i in range(la,len(L)):
            for j in range(rb,min(len(R),b+1-i)):
                if self.seam(L[i],R[j],w[16],w[17])+i+j<=b:return 'ACCEPT'
        return 'join'
    def report(self):
        seen={0,1};todo=[v for x in self.steps for v in x[0]]+list(self.steps.values())
        while todo:
            n=todo.pop()
            if n in seen:continue
            seen.add(n);todo.extend(self.nodes[n])
        order=sorted(seen)
        compact={a:i for i,a in enumerate(order)}
        raw=b''.join(struct.pack('<IIII',*(compact[x] for x in self.nodes[n])) for n in order[2:])
        return dict(all_nodes=len(self.nodes),retained_nodes=len(order)-2,
            step_records=len(self.steps),image_subproblems=self.post.cache_info().currsize,
            seam_subproblems=self.seam.cache_info().currsize,raw_node_bytes=len(raw),
            zlib_node_bytes=len(zlib.compress(raw,9)))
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
