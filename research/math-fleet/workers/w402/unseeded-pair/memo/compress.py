"""Compress a previously verified full search by reusing completed equal labelled matrices.

The original physical replay still visits every input node. Only subtrees with
an explicit two-mark-preserving permutation can be omitted from the output.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'sixteen-at-leaves'))
from replay import Replay,indices
import hashlib,json

MASK=(1<<32)-1
def canonical(rows):
    """Color signatures refine an ordering. The key contains every edge bit."""
    n=len(rows)
    colors=[i+117 if i<2 else row.bit_count()+1 for i,row in enumerate(rows)]
    for depth in range(6):
        refined=[]
        for x,row in enumerate(rows):
            adjacent=[colors[i] for i in indices(row)]
            total=sum(adjacent)&MASK
            second=sum((v^0x459)*(v^0x71f) for v in adjacent)&MASK
            value=((colors[x]^depth^0x7db1f6)*0x1f123bb5+
                   total*0x1f123bb5+second*0x05491391)&MASK
            refined.append(value^(value>>16))
        colors=refined
    order=[0,1]+sorted(range(2,n),key=lambda i:(colors[i],i))
    image={v:i for i,v in enumerate(order)}
    key=tuple(sum(1<<image[y] for y in indices(rows[x])) for x in order)
    return key,order

def varint(n):
    assert n>=0
    out=bytearray()
    while n>=128:
        out.append(128|(n&127))
        n>>=7
    out.append(n)
    return out

def encode_maps(aliases):
    encoded=bytearray(varint(len(aliases)))
    previous=0
    for current,reference,image in aliases:
        encoded.extend(varint(current-previous))
        encoded.extend(varint(current-reference))
        encoded.extend(varint(len(image)))
        previous=current
        assert image[:2]==[0,1] and sorted(image)==list(range(len(image)))
        unused=list(range(2,len(image)))
        rank=0
        for y in image[2:]:
            digit=unused.index(y)
            rank=rank*len(unused)+digit
            unused.pop(digit)
        encoded.extend(varint(rank))
    return encoded

class Compress(Replay):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.hidden=False
        self.bank={}
        self.raw_out=bytearray()
        self.bits_out=bytearray()
        self.nbits=0
        self.aliases=[]
        self.kept_rings=[]
    def pivot(self,eligible):
        pivot=super().pivot(eligible)
        if not self.hidden:
            digit=eligible.index(pivot)
            width=(len(eligible)-1).bit_length()
            for k in range(width):
                if self.nbits%8==0: self.bits_out.append(0)
                self.bits_out[-1]|=((digit>>k)&1)<<(self.nbits%8)
                self.nbits+=1
        return pivot
    def node(self,rows):
        if self.hidden:
            return super().node(rows)
        key,order=canonical(rows)
        cursor=len(self.raw_out)
        if key in self.bank:
            reference,original_order,original_rows=self.bank[key]
            image=[None]*len(rows)
            for i,vertex in enumerate(original_order):
                image[vertex]=order[i]
            assert image[:2]==[0,1] and len(set(image))==len(rows)
            assert all((old>>j)&1 == (rows[image[i]]>>image[j])&1
                       for i,old in enumerate(original_rows) for j in range(len(rows)))
            self.raw_out.append(25)
            self.aliases.append((cursor,reference,image))
            self.hidden=True
            super().node(rows)
            self.hidden=False
            return
        code=self.tape[self.cursor]
        self.raw_out.append(code)
        if code==24: self.kept_rings.append(self.closures[self.finished])
        super().node(rows)
        self.bank[key]=(cursor,order,tuple(rows))
