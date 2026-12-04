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
        if len(self.nodes)>=700000:raise Budget("700000 interned nodes")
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
    def post(self,src,q,pre,cap,tail=False):
        if not src:return 0
        n,off=divmod(src,32)
        if off>cap:return 0
        ans=self._post(n,q,pre,cap-off,tail)
        return ans+off if ans else 0
    @lru_cache(None)
    def _post(self,n,q,pre,cap,tail):
        if n==1:return 32 if q&1 else 0
        lev=self.level[n];out=[0]*4
        for d,s in enumerate(self.nodes[n]):
            if not s:continue
            for y,k,cost in moves(q,lev>2 and not tail,pre&1,d):
                t=self.post(s,k,pre>>1,cap-cost,tail)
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
class Budget(Exception):pass
def run(masks,b):
    import resource,signal
    s=Lower();start=time.monotonic();v=0
    for m in masks:
        u=32
        for c in range(32,-1,-1):
            d=((m>>c)&1)+2*((m>>(33+c))&1);ls=[0]*4;ls[d]=u;u=s.mk(33-c,ls)
        v=s.minimum(v,u)
    def reachable(v):
        seen=set();todo=[v//32]
        while todo:
            n=todo.pop()
            if n<2 or n in seen:continue
            seen.add(n);todo.extend(x//32 for x in s.nodes[n] if x)
        return len(seen)
    print('START',len(masks),'nodes',reachable(v),'intern',len(s.nodes),'time',round(time.monotonic()-start,2),flush=True)
    def timed(signum,frame):raise Budget("60 seconds per row")
    signal.signal(signal.SIGALRM,timed)
    for row in range(17):
        old=v
        try:
            reserve=[0,0,0,0,2,2,2,2,2,4,4,5,5,5,5,5,5,5][16-row]
            signal.alarm(60);v=s.post(v,1,0,b-reserve,row>=15);signal.alarm(0)
        except Budget as e:
            print('BUDGET',row,str(e),'nodes',len(s.nodes),'posts',s._post.cache_info().currsize,'rss-kb',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,round(time.monotonic()-start,2),flush=True);return
        print('ROW',row+1,'frontier_nodes',reachable(v),'intern',len(s.nodes),'posts',s._post.cache_info().currsize,'minimum',v%32 if v else None,'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'time',round(time.monotonic()-start,2),flush=True)
        if not v:break
    if v:print('END',v,flush=True)
if __name__=='__main__':
    run([int(x,16) for x in sys.stdin.read().split()],int(sys.argv[1]))
