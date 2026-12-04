"""Compute exact column images symbolically with a small row automaton."""
import collections
import itertools
import json
from pathlib import Path
import sys
import time

# A finalized row of a column group has one bit in each of the three columns.
SHAPES=((0,0,0),(7,1,1),(7,4,4),(1,1,7),(4,4,7))
def dfa_transition(subset, word, can_start):
    result=0
    while subset:
        b=subset&-subset;subset^=b
        low,high=divmod(b.bit_length()-1,8)[::-1]
        for x,y,z in SHAPES if can_start else SHAPES[:1]:
            if not(low&x or high&y) and (low|x)==word:
                result|=1<<((high|y)+8*z)
    return result

class Relation:
    def __init__(self,h):
        self.h=h
        self.nodes=[None,None]
        self.level=[0,0]
        self.unique={}
        self.union_cache={}
        self.post_cache={}
        self.local_cache={}
        self.accept_counts={0:0,1:1}
        self.zero=1
        for lev in range(1,h+3):
            self.zero=self.mk(lev,(self.zero,0,0,0))
        self.frontier_caches={}
        self.frontier_ids={0,self.zero}
    def mk(self,lev,quad):
        if not any(quad):return 0
        key=(lev,*quad)
        i=self.unique.get(key)
        if i is None:
            i=len(self.nodes);self.unique[key]=i;self.nodes.append(quad);self.level.append(lev)
        return i
    def union(self,a,b):
        if not a or a==b:return b
        if not b:return a
        if a>b:a,b=b,a
        key=(a,b)
        hit=self.union_cache.get(key)
        if hit is not None:return hit
        assert self.level[a]==self.level[b] and self.level[a]>0
        c=self.mk(self.level[a],tuple(self.union(x,y) for x,y in zip(self.nodes[a],self.nodes[b])))
        self.union_cache[key]=c
        return c
    def local(self,q,can_start,desired,pair):
        key=(q,can_start,desired,pair)
        hit=self.local_cache.get(key)
        if hit is not None:return hit
        u,v=pair&1,pair>>1;out=set()
        for g in range(8):
            x,y,z=g&1,(g>>1)&1,g>>2
            if u&x or v&y or (desired<2 and (u|x)!=desired):continue
            nxt=dfa_transition(q,g,can_start)
            if nxt:out.add(((v|y)+2*z,nxt))
        self.local_cache[key]=sorted(out)
        return self.local_cache[key]
    def post(self,src,q,target,tail):
        if not src or not q:return 0
        if src==1:return int(q&1!=0)
        key=(src,q,target,tail)
        if key in self.post_cache:return self.post_cache[key]
        lev=self.level[src];inside=lev>2
        desired=target&1 if inside else 2
        out=[0,0,0,0]
        for pair,child in enumerate(self.nodes[src]):
            if not child:continue
            for digit,nxt in self.local(q,inside and not tail,desired,pair):
                candidate=self.post(child,nxt,target>>1,tail)
                out[digit]=self.union(out[digit],candidate)
        value=self.mk(lev,tuple(out))
        self.post_cache[key]=value
        return value
    def step(self,src,target,tail):
        key=(src,target,bool(tail))
        if key not in self.frontier_caches:
            self.frontier_caches[key]=self.post(src,1,target,tail)
            self.frontier_ids.add(self.frontier_caches[key])
        return self.frontier_caches[key]
    def count(self,x):
        if x not in self.accept_counts:self.accept_counts[x]=sum(self.count(i) for i in self.nodes[x])
        return self.accept_counts[x]
    def sequence(self,holes):
        target=[(1<<self.h)-1]*33
        for r,c in holes:
            if r<self.h:target[c]&=~(1<<r)
        front=[self.zero]
        for j,t in enumerate(target):front.append(self.step(front[-1],t,j>=31))
        return front
    def retained(self):
        avoid={0,1};todo=list(self.frontier_ids)
        while todo:
            i=todo.pop()
            if i not in avoid:avoid.add(i);todo+=list(self.nodes[i])
        return sorted(i for i in avoid if i>1)
    def stats(self):
        return dict(frontier_roots=len(self.frontier_ids),frontier_transitions=len(self.frontier_caches),
                    retained_mdd_nodes=len(self.retained()),all_interned_nodes=len(self.nodes)-2,
                    union_subproblems=len(self.union_cache),post_subproblems=len(self.post_cache),
                    local_table_entries=len(self.local_cache),peak_concrete_frontier=max(map(self.count,self.frontier_ids)))
def fixed():
    archived=json.loads(Path(sys.argv[1]).read_text())
    d=Relation(16);start=time.monotonic()
    for sample in archived['direct']:
        seq=d.sequence(sample['holes'])
        assert list(map(d.count,seq))==sample['forward_counts']
        assert seq[-1]==d.zero
    print(json.dumps(dict(mode='six known height16 survivors only',
          checked_column_frontiers=6*34,elapsed=time.monotonic()-start,**d.stats()),indent=2))
if __name__=='__main__':fixed()
