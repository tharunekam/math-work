"""Packed breadth-first replay of an existing rank certificate. No split search."""
from collections import Counter
from pathlib import Path
import argparse
import json
import time


class Transpose:
    def __init__(self, width):
        k = width.bit_length()-1
        assert 1<<k==width
        old = list(range(8+k))
        desired = list(range(8,8+k))+list(range(8))
        self.swaps=[]
        self.width=width
        for a, axis in enumerate(desired):
            b=old.index(axis)
            if a==b:
                continue
            assert a<b
            mask=bytearray(32*width)
            for i in range(256*width):
                if i&(1<<a) and not i&(1<<b):
                    mask[i//8] |= 1<<(i%8)
            self.swaps.append(((1<<b)-(1<<a),int.from_bytes(mask,'little')))
            old[a],old[b]=old[b],old[a]
        assert old==desired

    @staticmethod
    def transpose(x, swaps):
        for shift, mask in swaps:
            change=(x^(x>>shift))&mask
            x ^= change^(change<<shift)
        return x

    def pack(self, boards):
        scalar=int.from_bytes(b''.join(n.to_bytes(32,'little') for n in boards),'little')
        return self.transpose(scalar,self.swaps)

    def unpack(self, plane, count):
        scalar=self.transpose(plane,reversed(self.swaps))
        data=scalar.to_bytes(32*self.width,'little')
        return [int.from_bytes(data[i:i+32],'little') for i in range(0,32*count,32)]


class Packed:
    def __init__(self, width):
        self.width=width
        self.cover=(1<<(218*width))-1
        self.lanes=(1<<width)-1
        self.broadcast=self.cover//self.lanes
        self.red_steps=[(width*d,(1<<((218-2*d)*width))-1) for d in range(1,109)]
        self.blue_steps=[(width*d,(1<<((218-14*d)*width))-1) for d in range(1,16)]
        self.rounds=0
        self.waves=Counter()
        self.scalar_rounds=0
        self.batches=0
        self.projected=Counter()
        self.transpose=Transpose(width)

    def any_lane(self, x):
        for s in (1,2,4,8,16,32,64,128):
            x |= x>>(s*self.width)
        return x&self.lanes

    def sweep(self,r,b):
        bn=b
        for h, valid in self.red_steps:
            mid=r>>h; end=mid>>h
            bn |= (mid&end&valid)|((r&end&valid)<<h)|((r&mid&valid)<<(2*h))
        bad=r&bn
        extra=0
        for h, valid in self.blue_steps:
            a1=bn;m1=self.cover
            def join(x,y,a,m,s):
                shifted=a>>s
                return x&shifted,(y&shifted)|(x&(m>>s))
            a2,m2=join(a1,m1,a1,m1,h)
            a4,m4=join(a2,m2,a2,m2,2*h)
            a8,m8=join(a4,m4,a4,m4,4*h)
            a12,m12=join(a8,m8,a4,m4,8*h)
            a14,m14=join(a12,m12,a2,m2,12*h)
            a15,m15=join(a14,m14,a1,m1,14*h)
            bad |= a15&valid
            x=m15&valid
            for stride in (1,2,4,7): x |= x<<(stride*h)
            extra |= x^(x&bn)
        rn=r|extra
        return rn,bn,self.any_lane(bad|(rn&bn))

    def propagate(self, boards):
        self.batches+=1
        lanes=len(boards)
        r=self.transpose.pack(p[0] for p in boards)
        b=self.transpose.pack(p[1] for p in boards)
        active=(1<<lanes)-1
        dead=0
        for i in range(1,219):
            self.rounds+=1
            self.scalar_rounds+=active.bit_count()
            for group in (16,64,128,256):
                if group<=self.width:
                    mask=(1<<group)-1
                    self.projected[group]+=sum(bool((active>>offset)&mask) for offset in range(0,lanes,group))
            rn,bn,conflict=self.sweep(r,b)
            changed=self.any_lane((rn^r)|(bn^b))
            dead |= conflict
            active &= changed & ~conflict
            if conflict:
                erase=self.broadcast*conflict
                rn &= ~erase; bn &= ~erase
            r,b=rn,bn
            if not active:
                self.waves[i]+=1
                return dead,self.transpose.unpack(r,lanes),self.transpose.unpack(b,lanes)
        raise RuntimeError('propagation fuel exhausted')


class Rank:
    def __init__(self,path,cnf):
        self.data=path.read_bytes();self.position=0
        self.masks=[]
        for l in cnf.read_text().splitlines():
            if l and l[0] not in 'cp':
                row=list(map(int,l.split()[:-1]))
                if len(row)>1 and min(row)>0: self.masks.append(sum(1<<(x-1) for x in row))
    def bit(self):
        p=self.position; self.position+=1
        if p>=831407: raise RuntimeError('rank exhausted')
        return (self.data[p//8]>>(7-p%8))&1
    def site(self,r,b):
        size=16; chosen=0
        for m in self.masks:
            if not r&m:
                free=m&~b; count=free.bit_count()
                if count<size:
                    size,chosen=count,free
                    if size<=2: break
        if not 2<=size<=15: raise RuntimeError('rank on nonquiescent or satisfied node')
        width=(size-1).bit_length(); cutoff=(1<<width)-size; rank=0
        for _ in range(width-1): rank=2*rank+self.bit()
        if rank>=cutoff: rank=2*rank+self.bit()-cutoff
        for _ in range(rank): chosen &= chosen-1
        return chosen&-chosen


def main():
    arg=argparse.ArgumentParser();arg.add_argument('width',type=int);arg.add_argument('--depth',type=int,default=47);arg.add_argument('--report',type=Path,required=True);a=arg.parse_args()
    root=Path(__file__).resolve().parents[1];packed=Packed(a.width)
    cert=Rank(root/'packed/child1-bfs.rank',root/'z3/canonical-child1-r101.cnf')
    audit=(root/'packed/child1-bfs.nodes').read_bytes()
    levels=[];frontier=[(sum(1<<i for i in (101,108,112,217)),sum(1<<i for i in (109,110,111)))];nodes=branches=0;start=time.monotonic()
    for depth in range(a.depth+1):
        if not frontier: break
        next_level=[];before=packed.rounds;batch=packed.batches
        for j in range(0,len(frontier),a.width):
            layer=frontier[j:j+a.width]; dead,red,blue=packed.propagate(layer)
            for v,(r,b) in enumerate(zip(red,blue)):
                reference=audit[nodes];nodes+=1
                if dead>>v&1:
                    if reference: raise RuntimeError('closed an open node')
                else:
                    bit=cert.site(r,b)
                    if bit.bit_length()!=reference: raise RuntimeError('split disagrees with DFS reference')
                    branches+=1;next_level.extend(((r|bit,b),(r,b|bit)))
        levels.append(dict(depth=depth,nodes=len(frontier),batches=packed.batches-batch,sweeps=packed.rounds-before))
        frontier=next_level
        if not frontier and (nodes!=len(audit) or cert.position!=831407): raise RuntimeError('unused certificate suffix')
        report=dict(complete=not frontier,width=a.width,nodes=nodes,batches=packed.batches,branches=branches,closed_leaves=nodes-branches,packed_sweeps=packed.rounds,equivalent_scalar_sweeps=packed.scalar_rounds,packed_distance_iterations=123*packed.rounds,exact_sweeps_at_smaller_widths=packed.projected,rank_position=cert.position,transpose_steps=len(packed.transpose.swaps),max_sweeps_per_batch=max(packed.waves),sweep_counts=packed.waves,seconds=time.monotonic()-start,levels=levels)
        a.report.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__': main()
