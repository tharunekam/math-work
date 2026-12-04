"""Decode the standalone physical p00 capsule and independently check its explanation."""
import argparse
import collections
import itertools
import json
from pathlib import Path
import subprocess
from measure import decode, digest, independent_replay, make_input, read_artifact

class Reader:
    def __init__(self, data):
        self.data=data
        self.pos=0
    def take(self,n):
        if not 0<=n<=len(self.data)-self.pos:raise ValueError("truncated data")
        result=self.data[self.pos:self.pos+n];self.pos+=n
        return result
    def integer(self):
        shift=0;v=0
        while shift<=63:
            b=self.take(1)[0];v|=(b&127)<<shift
            if b<128:return v
            shift+=7
        raise ValueError("oversized integer")
    def exhausted(self):
        if self.pos!=len(self.data):raise ValueError("trailing bytes")
    def deltas(self,n):
        v=0;out=[]
        for _ in range(n):v+=self.integer();out.append(v)
        return out

def parse(data):
    src=Reader(data);tags=Reader(src.take(src.integer()));trees=Reader(src.take(src.integer()))
    unused, learned=decode(b'\0'+src.take(len(src.data)-src.pos))
    assert not unused
    shapes=[0]; incident=[[] for _ in range(1089)]
    for r,c,a,b in itertools.product(range(31),range(31),(0,2),(0,2)):
        cells={33*(r+a)+c+j for j in range(3)}|{33*(r+j)+c+b for j in range(3)}
        assert len(cells)==5
        for p in cells:incident[p].append(len(shapes))
        shapes.append(sum(1<<p for p in cells))
    cutrows=[]; nodes=0
    for _ in range(trees.integer()):
        cells=trees.deltas(trees.integer())
        assert len(set(cells))==len(cells)>0 and all(0<=p<1089 for p in cells)
        proof=Reader(trees.take(trees.integer()))
        def check(occ):
            nonlocal nodes
            nodes+=1
            p=cells[proof.take(1)[0]]
            assert not (occ>>p)&1
            for t in incident[p]:
                if not occ&shapes[t]:check(occ|shapes[t])
        check(0);proof.exhausted();cutrows.append([3845+p for p in cells])
    trees.exhausted()
    base=[];previous=collections.defaultdict(int);caps=(2,5,5,2)
    for _ in range(tags.integer()):
        k=tags.take(1)[0]
        assert 0<=k<=8
        args=[]
        for j in range(2 if k in (1,2) else 1):
            z=tags.integer();x=previous[k,j]+(z//2 if z%2==0 else -(z//2+1))
            assert x>=0
            previous[k,j]=x;args.append(x)
        v=args[0]
        if k==0:
            assert v<1089;clause=incident[v]+[3845+v]
        elif k==1:
            t=v+1;u=t+args[1]
            assert 1<=t<u<=3844 and shapes[t]&shapes[u];clause=[-t,-u]
        elif k==2:
            t=v+1;p=args[1];assert 1<=t<=3844 and p<1089 and (shapes[t]>>p)&1
            clause=[-t,-(3845+p)]
        elif 3<=k<=6:
            cell,j=divmod(v,5) if k in (4,5) else (v,0)
            q,i=divmod(cell,256);assert q<4
            cap=caps[q];origin=(17*(q//2),17*(q%2))
            h=3845+(origin[0]+i//16)*33+origin[1]+i%16
            z=4934+256*sum(caps[:q])+i*cap
            assert (k==3 or i>0) and j<cap
            if k==3:clause=[-h,z]
            elif k==4:clause=[-(z-cap+j),z+j]
            elif k==5:
                assert j+1<cap;clause=[-h,-(z-cap+j),z+j+1]
            else:clause=[-h,-(z-1)]
        elif k==7:
            p,s=divmod(v,2);r,c=divmod(p,33);assert p<1089
            if r==16 or c==16:assert not s
            else:
                assert (r<16 and c<16) or (r>16 and c>16)
                assert bool(s)==((r,c) in {(2,3),(3,0),(30,29),(29,32)})
            clause=[3845+p if s else -(3845+p)]
        else:clause=cutrows[v]
        base.append(clause)
    tags.exhausted();src.exhausted()
    return base,learned,nodes

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("physical",type=Path);p.add_argument("reconstructor",type=Path)
    p.add_argument("--original",type=Path);p.add_argument("--id-capsule",type=Path)
    a=p.parse_args();data=a.physical.read_bytes()
    base,learned,nodes=parse(data)
    result=dict(wire_sha256=digest(data),physical_inputs=len(base),learned_rows=len(learned),cut_tree_nodes=nodes)
    if a.original or a.id_capsule:
        assert a.original and a.id_capsule
        historical,_=read_artifact(a.original);ids,raw=decode(a.id_capsule.read_bytes())
        assert raw==learned and len(ids)==len(base)
        assert all(sorted(historical[i-1])==sorted(c) for i,c in zip(ids,base))
        result["source_rows_independently_matched"]=len(base)
    native=subprocess.run([str(a.reconstructor.resolve()),"--reasons"],input=make_input(base,range(1,len(base)+1),learned),
                          capture_output=True,check=True)
    result.update(independent_replay(native.stdout,base+learned,len(base)))
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
