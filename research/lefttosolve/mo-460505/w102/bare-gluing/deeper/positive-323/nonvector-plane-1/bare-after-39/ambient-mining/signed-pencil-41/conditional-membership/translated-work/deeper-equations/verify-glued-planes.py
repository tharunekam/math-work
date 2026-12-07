"""Independently replay physical signed lines and equality of translated 27-point planes.

A P event identifies all 2187 point-membership statements. Four distinct shared
points, or a shared triple contradicted by its prescribed signed line, certify it.
The compact mode materializes a standalone event list from any terminal conflict.
"""
import argparse
import json
import struct
import sys
from array import array
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

N = 2187
F = 3481
FLAG_HASH = "6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea"
CLASS_HASH = "ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93"
SMALL = [[sum(((x//j+y//j)%3)*j for j in (1,3,9,27)) for y in range(81)] for x in range(81)]
def add(x,y): return SMALL[x%81][y%81] + 81*SMALL[x//81][y//81]
NEG = [add(x,x) for x in range(N)]
def sub(x,y): return add(x,NEG[y])
def axis(x,y):
    d = sub(x,y)
    return min(d,NEG[d])

class Physical:
    def __init__(self, work):
        raw = (work/"export.groups").read_bytes()
        flags = (work/"physical-6118.bin").read_bytes()
        assert sha256(raw).hexdigest()==CLASS_HASH and sha256(flags).hexdigest()==FLAG_HASH
        self.ids = array("I")
        self.ids.frombytes(raw)
        if sys.byteorder!="little": self.ids.byteswap()
        assert len(self.ids)==len(flags)==F*N
        self.base = bytearray(len(flags))
        for k,v in zip(self.ids,flags):
            if v: self.base[k] |= v
        assert 3 not in self.base
        self.axes = dict(tuple(map(int,row.split())) for row in (work/"native-initial.txt").read_text().splitlines())
        assert len(self.axes)==109

class Checker:
    def __init__(self, physical, t, explain):
        self.data=physical
        self.sign=dict(physical.axes)
        z=sub(t,41)
        for a in {41,axis(41,z),axis(z,0)}: assert self.sign.setdefault(a,t)==t
        self.parents={}
        self.size={}
        self.witness={}
        self.actions=[]
        self.premises=[]
        self.edges=defaultdict(list)
        self.explain=explain
        self.terminal=None
        self.counts=[0,0]
        self.planes=0
        self.new_plane_links=0
    def root(self,k):
        u=k
        while u in self.parents: u=self.parents[u]
        while k!=u: v=self.parents[k];self.parents[k]=u;k=v
        return u
    def known(self,k):
        u=self.root(k)
        return self.witness.get(u,u if self.data.base[u] else -1)
    def value(self,k):
        w=self.known(k)
        return 0 if w<0 else self.data.base[w]
    def start(self,action,cells):
        src=[self.data.ids[cell] for cell in cells]
        assert all(self.value(k)==1 for k in src)
        if self.explain:
            self.premises.append([(k,self.known(k)) for k in src])
            self.actions.append(action)
    def join(self,c,d,plane=False):
        a,b=self.data.ids[c],self.data.ids[d]
        ra,rb=self.root(a),self.root(b)
        if ra==rb: return
        v,w=self.known(ra),self.known(rb)
        if v!=-1 and w!=-1 and self.data.base[v]!=self.data.base[w]:
            self.terminal=[(a,v),(b,w)]
            return
        if self.size.get(ra,1)<self.size.get(rb,1): ra,rb=rb,ra
        self.parents[rb]=ra
        self.size[ra]=self.size.get(ra,1)+self.size.pop(rb,1)
        if v!=-1 or w!=-1:self.witness[ra]=v if v!=-1 else w
        self.witness.pop(rb,None)
        if self.explain:
            event=len(self.actions)-1
            self.edges[a].append((b,event));self.edges[b].append((a,event))
        if plane:self.new_plane_links+=1
    def line(self,args):
        f,x,y,z,d,t=args
        assert 0<=f<F and all(0<=p<N for p in (x,y,z))
        assert len({x,y,z})==3 and axis(x,y)==d
        assert self.sign[d]==self.sign[axis(x,z)]==self.sign[axis(y,z)]==t==add(x,add(y,z))
        self.start(["L",*args], [f*N+x])
        self.join(f*N+y,f*N+z)
        self.counts[0]+=1
    def plane(self,args):
        f,g,s,n,*shared=args
        assert 0<=f<F and 0<=g<F and 0<=s<N and (f!=g or s!=0)
        assert len(shared)==len(set(shared))==n and n in (3,4) and all(0<=p<N for p in shared)
        if n==3:
            a,b,c=shared;total=add(a,add(b,c))
            assert any(self.sign[d]!=total for d in [axis(a,b),axis(a,c),axis(b,c)] if d in self.sign)
        cells=[f*N+x for x in shared]+[g*N+sub(x,s) for x in shared]
        self.start(["P",*args],cells)
        for x in range(N):
            self.join(f*N+x,g*N+sub(x,s),True)
            if self.terminal:break
        self.planes+=1
    def core(self):
        assert self.explain and self.terminal
        node_parent,depth,edge={},{},{}
        for k in self.edges:
            if k in node_parent:continue
            node_parent[k]=k;depth[k]=0;todo=[k]
            while todo:
                a=todo.pop()
                for b,e in self.edges[a]:
                    if b in node_parent:continue
                    node_parent[b]=a;depth[b]=depth[a]+1;edge[b]=e;todo.append(b)
        def path(a,b):
            if a==b:return []
            assert a in depth and b in depth
            found=[]
            while a!=b:
                if depth[a]>=depth[b]:found.append(edge[a]);a=node_parent[a]
                else:found.append(edge[b]);b=node_parent[b]
            return found
        needed=set();todo=[len(self.actions)-1]
        for a,b in self.terminal:todo.extend(path(a,b))
        while todo:
            idx=todo.pop()
            if idx in needed:continue
            needed.add(idx)
            for a,b in self.premises[idx]:
                ancestors=path(a,b)
                assert all(e<idx for e in ancestors)
                todo.extend(ancestors)
        return [self.actions[i] for i in sorted(needed)]

def process(data,work,t,mode):
    test=Checker(data,t,mode=="extract")
    if mode=="certificate":
        raw=json.loads((work/f"signed-plane-conflict-{t}.json").read_text())
        assert raw["assumption"]==[41,t] and raw["source_flags"]==FLAG_HASH and raw["source_classes"]==CLASS_HASH
        for action,*args in raw["events"]:
            assert not test.terminal
            {"L":test.line,"P":test.plane}[action](args)
        assert test.terminal
        print(t,"compact physical replay",test.counts[0],"lines",test.planes,"planes",flush=True)
        return
    for e in struct.iter_unpack("<6H",(work/f"trace-{t}.bin").read_bytes()):
        test.line(e)
        assert not test.terminal
    old=test.counts[0]
    end=False
    for l in (work/f"new-glue-{t}.txt").read_text().splitlines():
        op,*args=l.split()
        if op=="X":
            assert test.terminal
            end=True
            continue
        assert not end and not test.terminal
        {"L":test.line,"P":test.plane}[op](list(map(int,args)))
    assert bool(test.terminal)==end
    print(t,"baseline",old,"subsequent",test.counts[0]-old,"lines",test.planes,"planes",test.new_plane_links,"new equivalences","conflict",end,flush=True)
    if end and mode=="extract":
        ev=test.core()
        obj={"assumption":[41,t],"source_flags":FLAG_HASH,"source_classes":CLASS_HASH,"events":ev}
        (work/f"signed-plane-conflict-{t}.json").write_text(json.dumps(obj,separators=(",",":"))+"\n")
        process(data,work,t,"certificate")

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument("work",type=Path)
    cli.add_argument("mode",choices=("complete","extract","certificate"))
    cli.add_argument("totals",nargs="+",type=int)
    args=cli.parse_args()
    data=Physical(args.work)
    for t in args.totals:process(data,args.work,t,args.mode)

if __name__=="__main__":main()
