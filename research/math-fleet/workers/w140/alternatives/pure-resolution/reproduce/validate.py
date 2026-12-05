"""Decode the emitted Lean integer tables and compare every set to original LRAT references."""
from argparse import ArgumentParser
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re


def numerical_pages(source, prefix):
    pattern = '^def '+prefix+r'([0-9]+) : Array Nat := #\[([^\n]*)\]$'
    pages=sorted((int(page),[int(x,0) for x in data.split(',') if x]) for page,data in re.findall(pattern,source,re.M))
    if [n for n,_ in pages]!=list(range(len(pages))):raise ValueError('Noncontiguous numerical pages')
    return [v for _,page in pages for v in page]


def union(word):
    width=word%16;x=word//16;offset=0
    while x>1:
        high=x>>width;z=(high&-high).bit_length()-1
        if z<0:raise ValueError('Truncated Rice code')
        rest=high>>(z+1)
        gap=(((1<<z)+rest%(1<<z)-1)<<width)+x%(1<<width)
        item=offset+gap;yield item;offset=item+1;x=rest>>z
    if x!=1:raise ValueError('Missing Rice terminator')


def digit(book,x):
    pos=0
    while True:
        symbol=(book>>(10*pos))%1024
        if symbol>=512:return symbol-512,x
        if not symbol:raise ValueError('No membership symbol at tree node')
        pos+=1+(symbol if x%2 else 0);x>>=1


def decode(source):
    src=source.read_text()
    ids=numerical_pages(src,'setUnions');codes=numerical_pages(src,'memberships')
    if len(ids)!=len(codes):raise ValueError('Mismatched group lengths')
    tree=int(re.search(r'^def maskBook : Nat := (\S+)$',src,re.M)[1],0)
    g=int(re.search(r'let g := i / (\d+)',src)[1])
    start=int(re.search(r'if j < (\d+) then \[\] else',src)[1])
    answers=[]
    for idword,word in zip(ids,codes):
        last=0;sets=[[] for _ in range(g)]
        for j in union(idword):
            value,word=digit(tree,word)
            rotation=(last & -last).bit_length()-1 if last else 0
            last=((value<<rotation)| (value>>(g-rotation)))%(1<<g)
            assert last
            for k in range(g):
                if last & (1<<k):sets[k].append(j)
        if word!=1:raise ValueError('Membership stream not exhausted')
        answers.extend(sets)
    return start,answers


def validate(trace,source,sets_path=None):
    raw=gzip.decompress(trace.read_bytes())
    steps=[];old=set()
    for line in raw.splitlines():
        v=list(map(int,line.split()));hs=v[v.index(0,1)+1:-1]
        old.update(j for j in hs if j<=35751);steps.append((v[0],hs))
    index={j:i for i,j in enumerate(sorted(old)+[j for j,_ in steps])}
    start,actual=decode(source)
    if start!=len(old) or any(actual[len(steps):]):raise ValueError('Invalid encoded boundary')
    h=sha256();refs=0
    for k,(j,ordered) in enumerate(steps):
        expected=sorted({index[x] for x in ordered})
        if actual[k]!=expected:raise ValueError(f'Wrong parent set for global row {start+k}')
        if any(x>=start+k for x in actual[k]):raise ValueError('Cyclic reference')
        h.update((' '.join(map(str,actual[k]))+'\n').encode());refs+=len(actual[k])
    if sets_path is not None:
        sets_path.write_text(json.dumps(actual[:len(steps)],separators=(',',':'))+'\n')
    return dict(originals=start,learned=len(steps),parent_refs=refs,
                exact_set_table_sha256=h.hexdigest(),trace_sha256=sha256(raw).hexdigest(),
                source_sha256=sha256(source.read_bytes()).hexdigest(),all_parent_sets_match=True)
if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('trace',type=Path);p.add_argument('source',type=Path)
    p.add_argument('--sets',type=Path)
    a=p.parse_args();print(json.dumps(validate(a.trace,a.source,a.sets),indent=2))
