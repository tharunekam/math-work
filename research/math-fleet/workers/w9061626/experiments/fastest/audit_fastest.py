"""Decode every interval and Huffman integer directly from a proposed Lean file."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import re

def get_tree(text):
    expr=text.split("def nextChoice (c : Nat) : Nat × Nat :=",1)[1].split("def choice",1)[0]
    tokens=re.findall(r'if|then|else|\d+|[(),/%<c]',expr)
    pos=0
    def need(t):
        nonlocal pos
        assert tokens[pos]==t,(t,tokens[pos]);pos+=1
    def number():
        nonlocal pos
        x=int(tokens[pos]);pos+=1
        return x
    def read(depth):
        need('(')
        if tokens[pos]=='if':
            need('if');need('c');need('%')
            assert number()==2**(depth+1)
            need('<');assert number()==2**depth
            need('then');a=read(depth+1)
            need('else');b=read(depth+1)
            node=(a,b)
        else:
            d=number();need(',');need('c');need('/');assert number()==2**depth
            node=d
        need(')')
        return node
    tree=read(0)
    assert pos==len(tokens)
    return tree


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path);ap.add_argument('tsv',type=Path)
    a=ap.parse_args()
    src=a.source.read_text();tree=get_tree(src)
    rows={}
    for l in gzip.open(a.tsv,'rt'):
        i,j,k,s=l.split()
        rows[int(i),int(j)]=s[::-1] if int(k) else ''
    assert set(rows)=={(i,j) for i in range(25,35) for j in range(71)}
    form=r'private theorem block_(\d+)_(\d+) : Covered (\d+) (\d+) (\d+) :=\s+partsCover (\d+) (\d+) \[([^\]]+)\] (\d+) \(by decide \+kernel\)'
    groups=re.findall(form,src);ends={};used=set();freq=Counter();chunks=0
    for ai,al,i,lo,hi,ii,hh,entries,ll in groups:
        assert ai==i==ii and al==lo==ll and hi==hh
        i,lo,hi=map(int,(i,lo,hi));assert ends.get(i,0)==lo
        for stop,encoded in re.findall(r'\((\d+),(0x[0-9a-f]+)\)',entries):
            chunks+=1
            value=int(encoded,16)
            stop=int(stop);assert lo<stop<=hi
            for j in range(lo,stop):
                assert (i,j) not in used
                used.add((i,j))
                for expected in rows[i,j]:
                    node=tree
                    while isinstance(node,tuple):
                        node=node[value%2];value//=2
                    assert node==int(expected)
                    freq[node]+=1
            lo=stop
            assert value==0
        assert lo==hi
        ends[i]=hi
    assert used==set(rows) and set(ends.values())=={71}
    assert len(groups)==141 and chunks==550 and sum(freq.values())==758733
    print(json.dumps(dict(source_sha256=hashlib.sha256(a.source.read_bytes()).hexdigest(),
        tsv_gzip_sha256=hashlib.sha256(a.tsv.read_bytes()).hexdigest(),
        kernel_groups=len(groups),offset_groups=chunks,first_offsets=len(used),
        decoded_choices=sum(freq.values()),digits=dict(sorted(freq.items()))),indent=2))
if __name__=='__main__':main()
