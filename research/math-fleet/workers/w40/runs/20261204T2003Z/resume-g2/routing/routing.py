"""Bit-sliced unit propagation. The switch network permutes complete Boolean truth pairs."""
from itertools import groupby
from pathlib import Path
import argparse
from collections import Counter
import hashlib
import json
import lzma
import time

def bitmask(width, indices):
    data=bytearray((width+7)//8)
    for i in indices:data[i//8]|=1<<(i%8)
    return int.from_bytes(data,'little')

def switches(permutation):
    """Build stage controls for a Beneš permutation on an arbitrary power of two."""
    N=len(permutation);stages=2*(N.bit_length()-1)-1
    masks=[bytearray((2*N+7)//8) for _ in range(stages)]
    def mark(stage,index):
        pos=2*index
        masks[stage][pos//8]|=3<<(pos%8)
    def build(perm,k,offset):
        m=len(perm)
        if m==2:
            if perm[0]:mark(k,offset)
            return
        inv=[0]*m
        for i,j in enumerate(perm):inv[j]=i
        color=[-1]*m
        for start in range(m):
            if color[start]>=0:continue
            i=start;c=0
            while color[i]<0:
                color[i]=c
                color[i^1]=1-c
                i=inv[perm[i^1]^1]
        sub=[[],[]]
        for i in range(0,m,2):
            if color[i]:mark(k,offset+(i<<k))
            if color[inv[i]]:mark(stages-1-k,offset+(i<<k))
            for j in (0,1):sub[j].append(perm[i+(color[i]!=j)]//2)
        build(sub[0],k+1,offset);build(sub[1],k+1,offset+(1<<k))
    build(permutation,0,0)
    return [(2<<min(i,stages-1-i),int.from_bytes(b,'little')) for i,b in enumerate(masks)]

def permute(v,network):
    for shift,mask in network:
        q=(v^(v>>shift))&mask
        v^=q|(q<<shift)
    return v

class Circuit:
    def __init__(self,clauses):
        self.clauses=clauses;count=4*len(clauses);self.n=1<<(count-1).bit_length()
        self.width=2*self.n
        slots=[(c+[0]*4)[:4] for c in clauses]
        assert all(0<len(c)<=4 for c in clauses)
        vals=[x for row in slots for x in row]+[0]*(self.n-count)
        # Dummy ports never return a forced value to a geometric variable.
        keys=[abs(x) if x else -i-1 for i,x in enumerate(vals)]
        order=sorted(range(self.n),key=keys.__getitem__)
        pi=[0]*self.n
        for dest,source in enumerate(order):pi[source]=dest
        self.sw=switches(pi)
        # Certify the output coordinate of every wire by sending the bits of its input index.
        for k in range(self.n.bit_length()-1):
            inp=bitmask(self.width,(2*i for i in range(self.n) if (i>>k)&1))
            exp=bitmask(self.width,(2*j for j,i in enumerate(order) if (i>>k)&1))
            assert permute(inp,self.sw)==exp
        self.negative=bitmask(self.width,(2*i for i,x in enumerate(vals) if x<0))
        self.padding=bitmask(self.width,(2*i for i in range(count) if not vals[i]))
        self.starts=bitmask(self.width,range(0,2*count,8))
        self.ranges={}; groups=[]
        for key,items in groupby(enumerate(order),key=lambda it:keys[it[1]]):
            ix=list(items)
            if key>0:
                lo,hi=ix[0][0],ix[-1][0]+1
                groups.append((lo,hi));self.ranges[key]=(lo,hi)
        self.spread=[]
        for k in range(max(hi-lo for lo,hi in groups).bit_length()):
            d=1<<k
            # In a group, transfer the existing prefix into its next d ports.
            targets=(2*i+b for lo,hi in groups for i in range(lo+d,min(hi,lo+2*d)) for b in (0,1))
            self.spread.append((2*d,bitmask(self.width,targets)))
    def swap_sign(self,x):
        q=(x^(x>>1))&self.negative
        return x^q^(q<<1)
    def seed(self,units):
        x=0
        for u in units:
            if abs(u) in self.ranges:x|=1<<(2*self.ranges[abs(u)][0]+int(u>0))
        for d,m in self.spread:x|=(x<<d)&m
        return x
    def refute(self,units):
        s=self.seed(units)
        for step in range(1,1000):
            raw=self.swap_sign(permute(s,reversed(self.sw)))|self.padding
            a=raw&self.starts;b=(raw>>2)&self.starts;c=(raw>>4)&self.starts;d=(raw>>6)&self.starts
            if a&b&c&d:return step
            force=((b&c&d)<<1)|((a&c&d)<<3)|((a&b&d)<<5)|((a&b&c)<<7)
            fresh=permute(self.swap_sign(force),self.sw)
            for shift,mask in reversed(self.spread):fresh|=(fresh&mask)>>shift
            for shift,mask in self.spread:fresh|=(fresh<<shift)&mask
            t=s|fresh
            if t==s:return 0
            s=t
        raise RuntimeError("propagation did not stabilize")
def read_cnf(path):return [list(map(int,line.split()[:-1])) for line in path.read_text().splitlines() if line and line[0] not in 'pc']
def branches(tree):
    seq=iter(tree)
    def visit(path):
        v=next(seq)
        if not v:yield path;return
        yield from visit(path+[v]);yield from visit(path+[-v])
    yield from visit([])
    assert next(seq,None) is None
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('cnf','tree','receipt'):p.add_argument(k,type=Path)
    a=p.parse_args();clauses=read_cnf(a.cnf);t=time.monotonic();circ=Circuit(clauses);built=time.monotonic()-t
    raw=b''.join(x.to_bytes((circ.width+7)//8,'little') for _,x in circ.sw)
    xz=lzma.compress(raw)
    paths=list(branches(list(map(int,a.tree.read_text().split()))))
    t=time.monotonic();rounds=[circ.refute(path) for path in paths];clock=time.monotonic()-t
    assert all(rounds)
    rec={"scope":"Finite Python computational check of bit-parallel routing semantics. No Lean theorem claimed.",
         "cnf_sha256":hashlib.sha256(a.cnf.read_bytes()).hexdigest(),"tree_sha256":hashlib.sha256(a.tree.read_bytes()).hexdigest(),
         "clauses":len(clauses),"terminal_assignments":len(rounds),"wire_pairs":circ.n,"permutation_stages":len(circ.sw),
         "all_wire_destinations_checked":circ.n,"round_counts":dict(Counter(rounds)),"build_seconds":round(built,3),
         "refutation_seconds":round(clock,3),"network_mask_bytes":len(raw),"xz_network_bytes":len(xz)}
    a.receipt.write_text(json.dumps(rec,indent=2)+'\n');print(rec)
