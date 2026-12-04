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
class Families(Lower):
    def __init__(self):
        super().__init__()
        self.trie=[None,None];self.tkeys={}
        self.hcache={};self.retained=set();self.obligs=set()
    def tmk(self,digits):
        k=tuple(digits)
        if k not in self.tkeys:self.tkeys[k]=len(self.trie);self.trie.append(k)
        return self.tkeys[k]
    def trie_for(self,words):
        def make(ws):
            if not ws[0]:return 1
            by=[[] for _ in range(4)]
            for w in ws:by[w[0]].append(w[1:])
            return self.tmk([make(x) if x else 0 for x in by])
        return make(words)
    def family_half(self,key,cap):
        if (key,cap) in self.hcache:return self.hcache[key,cap]
        front={}
        def put(dst,key,val):
            if val:dst[key]=self.minimum(dst.get(key,0),val)
        for a,child in enumerate(self.trie[key]):
            if not child:continue
            for b,rest in enumerate(self.trie[child]):
                if rest:put(front,rest,self.singleton(a,b))
        prior=dict(front);depth=0
        while front and 1 not in front:
            self.retained.update(v//32 for v in front.values())
            out={}
            for state,v in front.items():
                for p,rest in enumerate(self.trie[state]):
                    if rest:put(out,rest,self.step(v,p,cap))
            front=out;depth+=1
            if depth==STRIDE or not front or 1 in front:
                for root,v in prior.items():
                    def emit(node,ps):
                        if len(ps)==depth:
                            self.obligs.add((v,front.get(node,0),ps,cap));return
                        for p,rest in enumerate(self.trie[node]):
                            if rest:emit(rest,ps+(p,))
                    emit(root,())
                prior=dict(front);depth=0
        assert len(front)<=1
        v=front.get(1,0);self.retained.add(v//32);self.hcache[key,cap]=v;return v
    def check(self,keyL,keyR,a,b,B):
        limit=B//2
        f=lambda v,cap:v%32 if v else cap+1
        la=f(self.family_half(keyL,limit),limit);rb=f(self.family_half(keyR,limit),limit)
        if la+rb>B:return 'first'
        l=self.family_half(keyL,B-rb)
        if not l:return 'left'
        r=self.family_half(keyR,B-l%32)
        if not r:return 'right'
        return 'join' if self.seam(l,r,a,b)>B else 'ACCEPT'
def partition(masks):
    from collections import defaultdict
    d=defaultdict(set);cls=defaultdict(set)
    for m in masks:
        w=tuple(((m>>j)&1)+2*((m>>(33+j))&1) for j in range(33))
        d[w[:18]].add(w[18:])
    for w,suffs in d.items():cls[(w[16:],tuple(sorted(suffs)))].add(w[:16])
    return cls

STRIDE=4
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
        try:ok=visit(n,t,0,0,cap-sc,tc-sc)
        finally:visit.cache_clear()
        return ok,visits
def run(masks,B):
    from collections import Counter
    import gc,resource
    t=time.monotonic();s=Families();cls=partition(masks);counts=Counter()
    for (seam,suffixes),prefixes in sorted(cls.items()):
        L=s.trie_for([p+seam for p in sorted(prefixes)])
        R=s.trie_for([tuple(reversed(seam+q)) for q in suffixes])
        result=s.check(L,R,*seam,B)
        if result=='ACCEPT':raise ValueError('compatible terminal pair')
        counts[result]+=1
    objs=sorted(s.obligs,key=lambda x:(len(x[2]),x[3],x[0],x[1],x[2]))
    s._post.cache_clear();s._min.cache_clear();s._seam.cache_clear();gc.collect()
    print('BEGIN',len(cls),len(objs),dict(counts),'types',dict(Counter((len(o[2]),o[3]) for o in objs)),round(time.monotonic()-t,2),flush=True)
    checker=Band(s);total=0;peak=0;timeouts=0;start=time.monotonic();okcount=0
    added=set();leaves=0;hard=[]
    def verify(src,dst,pres,limit):
        nonlocal total,peak,leaves
        try:
            yes,num=checker.check(src,dst,pres,limit,1200000)
            assert yes
            total+=num;peak=max(peak,num);leaves+=1;return
        except RuntimeError as e:
            if len(pres)<2:raise
        d=len(pres)//2;mid=src
        for p in pres[:d]:mid=s.step(mid,p,limit)
        added.add(mid//32);hard.append((len(pres),limit));verify(src,mid,pres[:d],limit);verify(mid,dst,pres[d:],limit)
    for i,(src,dst,pres,limit) in enumerate(objs):
        verify(src,dst,pres,limit);okcount+=1
        if i%25==24 or i+1==len(objs):print('CHECKED',i+1,okcount,leaves,total,peak,len(added),round(time.monotonic()-start,2),flush=True)
    reached={0,1};todo=[v//32 for o in objs for v in o[:2]]+list(added)
    while todo:
        n=todo.pop()
        if n in reached:continue
        reached.add(n);todo.extend(y//32 for y in s.nodes[n])
    print('EXHAUSTED',len(objs),leaves,total,peak,'splits',hard,'nodes',len(reached)-2,'elapsed',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    run([int(x,16) for x in sys.stdin.read().split()],int(sys.argv[1]))
