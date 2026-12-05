"""Compress graph masks against a local bank and recheck every recovered graph."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path

from compact_advice import Bits
from pack_local import render
from pack_ring import ALPHABET, digits, read_payload


def value(s):
    n = 0
    for v in s:
        n = 64*n+ALPHABET.index(v)
    return n


def split(text):
    raw = value(text)
    order = raw%32
    offset = 12+5*((raw//1024)%4)
    width = order*(order-1)//2
    header = raw%(1<<offset)
    fields = raw>>offset
    return offset,header,width,fields% (1<<width),fields>>width


def basis_for(fields):
    counter = Counter()
    for _,_,_,mask,_ in fields:
        while mask:
            bit=mask&-mask
            counter[bit.bit_length()-1] += 1
            mask ^= bit
    return sum(1<<i for i,count in counter.items() if 2*count>len(fields))


def write_graph(width,mask,basis):
    delta = mask^(basis%(1<<width))
    gaps = []
    lower = 0
    while delta:
        bit=delta&-delta
        pos=bit.bit_length()-1
        gaps.append(pos-lower)
        lower=pos+1
        delta ^= bit
    options=[]
    if len(gaps)<64:
        for shift in range(4):
            quotients = [x>>shift for x in gaps]
            if all(q<64 for q in quotients):
                options.append((8+len(gaps)*(1+shift)+sum(quotients),shift))
    best,shift=min(options,default=(width,0))
    data=Bits()
    if best>=width:
        data.put(0,1)
        data.put(mask,width)
    else:
        data.put(1,1)
        data.put(len(gaps),6)
        data.put(shift,2)
        for gap in gaps:
            data.put(0,gap>>shift)
            data.put(1,1)
            data.put(gap% (1<<shift),shift)
    return data


def read_graph(bits,width,basis):
    mode,bits=bits%2,bits//2
    if mode==0:
        return bits%(1<<width),bits>>width
    length,shift,bits=bits%64,(bits>>6)%4,bits>>8
    lower=change=0
    for _ in range(length):
        zeros=0
        while zeros<64 and bits%2==0:
            zeros+=1
            bits>>=1
        bits>>=1
        index=lower+(zeros<<shift)+bits%(1<<shift)
        change+=1<<index
        lower=index+1
        bits>>=shift
    return (basis%(1<<width))^change,bits


def compress(payload):
    compact,bases=[],[]
    for first in range(0,len(payload),32):
        block=payload[first:first+32]
        fields=[split(t) for t in block]
        basis=basis_for(fields)
        bases.append(basis)
        for original,(offset,header,width,mask,rest) in zip(block,fields):
            data=write_graph(width,mask,basis)
            combined=header+((data.value+(rest<<data.count))<<offset)
            text=digits(combined)
            observed=value(text)
            graph,tail=read_graph(observed>>offset,width,basis)
            rebuilt=(observed%(1<<offset))+((graph+(tail<<width))<<offset)
            if digits(rebuilt)!=original:
                raise ValueError("the compact graph cell changed its original witness bits")
            compact.append(text)
    return bases,compact


def render_compact(header,bases,compact,support="CompactLocal",decoder="decodeCompactLocalCell"):
    src,_=render(header,compact)
    array=",\n  ".join(hex(mask) for mask in bases)
    src=src.replace("import PackedLocal","import "+support)
    src=src.replace("private def entry",f"private def bases : Array ℕ := #[\n  {array}]\n\nprivate def entry")
    src=src.replace(f"decodeLocalCell {header['bound']} i text",
                    f"{decoder} {header['bound']} i (bases[k]?.getD 0) text")
    return src


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    header,payload=read_payload(args.archive,local=True)
    bases,compact=compress(payload)
    raw=render_compact(header,bases,compact).encode()
    if args.output.suffix==".gz":
        args.output.write_bytes(gzip.compress(raw,compresslevel=6,mtime=0))
    else:
        args.output.write_bytes(raw)
    print(json.dumps({"distance":header["distance"],"rows":len(payload),"old_chars":sum(map(len,payload)),
                      "new_chars":sum(map(len,compact)),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}))


if __name__=="__main__":
    main()
