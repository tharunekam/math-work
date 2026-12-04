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
        self.nodes=[None,None];self.level=[0,0];self.unique={};self.steps={};self.starts=set()
    def mk(self,lev,ls):
        if not any(ls):return 0
        off=min(a%32 for a in ls if a)
        k=tuple(a-off if a else 0 for a in ls);key=(lev,*k)
        n=self.unique.get(key)
        if n is None:n=len(self.nodes);self.unique[key]=n;self.level.append(lev);self.nodes.append(k)
        return 32*n+off
    def minimum(self,a,b):
        if not a or a==b:return b
        if not b:return a
        if a//32==b//32:return min(a,b)
        delta=min(a%32,b%32)
        a-=delta;b-=delta
        return self._min(min(a,b),max(a,b))+delta
    @lru_cache(None)
    def _min(self,a,b):
        n=a//32;m=b//32;da=a%32;db=b%32
        return self.mk(self.level[n],tuple(self.minimum(x+da if x else 0,y+db if y else 0) for x,y in zip(self.nodes[n],self.nodes[m])))
    @lru_cache(None)
    def singleton(self,a,b):
        s=32
        for r in range(16,-1,-1):
            ds=[0]*4;ds[((a>>r)&1)+2*((b>>r)&1)]=s;s=self.mk(17-r,ds)
        self.starts.add(s);return s
    def post(self,src,q,pre,cap):
        if not src:return 0
        n,off=divmod(src,32)
        if off>cap:return 0
        ans=self._post(n,q,pre,cap-off)
        return ans+off if ans else 0
    @lru_cache(None)
    def _post(self,n,q,pre,cap):
        if n==1:return 32 if q&1 else 0
        lev=self.level[n];out=[0]*4
        for d,s in enumerate(self.nodes[n]):
            if not s:continue
            for y,k,cost in moves(q,lev>2,pre&1,d):
                t=self.post(s,k,pre>>1,cap-cost)
                if t:out[y]=self.minimum(out[y],t+cost)
        return self.mk(lev,out)
    def step(self,v,p,cap):
        key=(v,p,cap)
        if key not in self.steps:self.steps[key]=self.post(v,1,p,cap)
        return self.steps[key]
    @lru_cache(None)
    def half(self,words,cap):
        v=self.singleton(*words[:2])
        for p in words[2:]:
            if not v:break
            v=self.step(v,p,cap)
        return v
    def seam(self,l,r,a,b):
        if not l or not r:return 999
        off=l%32+r%32
        return off+self._seam(l//32,r//32,a,b)
    @lru_cache(None)
    def _seam(self,l,r,a,b):
        if l==1:return 0
        found=999
        for x,s in enumerate(self.nodes[l]):
            if not s:continue
            for y,t in enumerate(self.nodes[r]):
                if not t:continue
                y=(y//2)+2*(y%2)
                if x&y!=(a&1)+2*(b&1):continue
                found=min(found,2-(x|y).bit_count()+self.seam(s,t,a>>1,b>>1))
        return found
    def exclude(self,mask,b):
        w=tuple(((mask>>i)&1)+2*((mask>>(33+i))&1) for i in range(33))
        left,right=w[:18],w[:15:-1]
        initial=b//2
        L=self.half(left,initial);R=self.half(right,initial)
        la=L%32 if L else initial+1;rb=R%32 if R else initial+1
        if la+rb>b:return 'first'
        L=self.half(left,b-rb)
        if not L:return 'left'
        la=L%32;R=self.half(right,b-la)
        if not R:return 'right'
        return 'join' if self.seam(L,R,w[16],w[17])>b else 'ACCEPT'
    def report(self):
        seen={0,1};todo=[v//32 for key,v in self.steps.items()]+[k[0]//32 for k in self.steps]
        while todo:
            n=todo.pop()
            if n in seen:continue
            seen.add(n);todo.extend(x//32 for x in self.nodes[n])
        order=sorted(seen);compact={v:i for i,v in enumerate(order)}
        wire=b''.join(struct.pack('<IIII',*(32*compact[x//32]+x%32 for x in self.nodes[n])) for n in order[2:])
        return dict(retained=len(order)-2,total=len(self.nodes)-2,steps=len(self.steps),post=self._post.cache_info().currsize,
            seam=self._seam.cache_info().currsize,raw_node_bytes=len(wire),zlib_node_bytes=len(zlib.compress(wire,9)))
class Band:
    def __init__(self,solver):
        self.s=solver
    @lru_cache(None)
    def groups(self,w):
        choices={(0,0,0)}
        for j in range(w):
            for a in (0,2):
                for b in (0,2):
                    u,v,z=t=tuple(sum(1<<(j+c) for c in range(3) if r==a or c==b) for r in range(3))
                    choices|={(x|u,y|v,k|z) for x,y,k in choices if not(x&u or y&v or k&z)}
        return tuple(sorted(choices))
    @lru_cache(None)
    def rows(self,w,lo,hi,inputdigit,fixed,can):
        seen=set();known=inputdigit|fixed
        for x,y,z in self.groups(w) if can else ((0,0,0),):
            occupied=lo|x
            if lo&x or hi&y or known&occupied:continue
            actual=known|occupied
            out=(actual>>w)&3;holes=w-(actual&((1<<w)-1)).bit_count()
            seen.add((out,hi|y,z,holes))
        return tuple(seen)
    def check(self,src,dst,pres,cap,limit=1500000):
        w=len(pres); fixed=[sum(((b>>r)&1)<<(i+2) for i,b in enumerate(pres)) for r in range(2)]+[0]*15
        s=self.s;visits=0
        @lru_cache(None)
        def visit(n,t,lo,hi,remaining,debt):
            nonlocal visits
            visits+=1
            if visits>limit:raise RuntimeError(('limit',visits))
            if remaining<0 or n==0:return True
            if n==1:
                return bool(lo or hi) or (t==1 and debt<=0)
            r=17-s.level[n]
            for d,edge in enumerate(s.nodes[n]):
                if not edge:continue
                m,sc=divmod(edge,32)
                if remaining<sc:continue
                for out,u,v,h in self.rows(w,lo,hi,d,fixed[r],r<15):
                    val=s.nodes[t][out] if t else 0
                    target,tc=divmod(val,32)
                    if not visit(m,target,u,v,remaining-sc-h,debt+tc-sc-h):return False
            return True
        if not src:return True,0
        n,sc=divmod(src,32);t,tc=divmod(dst,32)
        ok=visit(n,t,0,0,cap-sc,tc-sc)
        return ok,visits
def pilot(m):
    w=tuple(((m>>j)&1)+2*((m>>(33+j))&1) for j in range(33));s=Lower();check=Band(s)
    for d,cap,start in [(2,3,0),(3,3,0),(4,3,0),(3,4,0),(3,3,3),(4,4,0)]:
        src=s.singleton(*w[:2])
        for p in w[2:2+start]:src=s.step(src,p,cap)
        pres=w[2+start:2+start+d];dst=src
        for p in pres:dst=s.step(dst,p,cap)
        t=time.monotonic()
        try:ok,visits=check.check(src,dst,pres,cap)
        except RuntimeError as e:print('STOP',d,cap,start,str(e),flush=True);continue
        print('CHECK',d,cap,start,ok,visits,round(time.monotonic()-t,4),flush=True);assert ok
        if dst:
            bad,n=check.check(src,0,pres,cap);assert not bad
            print('NEGATIVE',d,cap,start,n,flush=True)
if __name__=='__main__':
    pilot(int(sys.argv[1],16))
