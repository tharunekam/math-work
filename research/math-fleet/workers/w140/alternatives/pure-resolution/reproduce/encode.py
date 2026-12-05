"""Losslessly encode exact RUP parent sets as block unions and membership codes."""
from argparse import ArgumentParser
from collections import Counter
import gzip
from hashlib import sha256
import heapq
import json
from pathlib import Path
import re


def huffman(frequency):
    queue=[]
    for k,(value,n) in enumerate(sorted(frequency.items())):
        heapq.heappush(queue,(n,k,value))
    k=len(queue)
    while len(queue)>1:
        a,_,left=heapq.heappop(queue); b,_,right=heapq.heappop(queue)
        heapq.heappush(queue,(a+b,k,(left,right)));k+=1
    tree=queue[0][2]
    code={}
    def pack(t,bits=0,length=0):
        if isinstance(t,int):
            code[t]=(bits,length)
            return [512+t]
        l=pack(t[0],bits,length+1);r=pack(t[1],bits+(1<<length),length+1)
        return [len(l)]+l+r
    packed=pack(tree)
    assert max(packed)<1024
    return code,sum(x<<(10*i) for i,x in enumerate(packed))


def table(name,rows,chunk=64):
    words=[]
    def lit(v):return min((str(v),hex(v)),key=len)
    for i in range(0,len(rows),chunk):
        words.append(f'def {name}{i//chunk} : Array Nat := #['+','.join(map(lit,rows[i:i+chunk]))+']')
    def look(lo,hi):
        if lo+1==hi:return f'{name}{lo}'
        md=(lo+hi)//2
        return f'(if i < {md*chunk} then {look(lo,md)} else {look(md,hi)})'
    words.append(f'def {name}Read (i : Nat) := ({look(0,len(words))}).getD (i % {chunk}) 0')
    return '\n'.join(words)+'\n'


def gaps(ids):
    return [x-(0 if k==0 else ids[k-1]+1) for k,x in enumerate(ids)]


def rice(ids):
    gaps_=gaps(ids)
    width=min(range(15),key=lambda w:sum(w+2*((v>>w)+1).bit_length()-1 for v in gaps_))
    x=1
    for gap in reversed(gaps_):
        rem=gap%(1<<width); q=(gap>>width)+1
        z=q.bit_length()-1
        suffix=(1<<z) | ((q-(1<<z))<<(z+1))
        x=(x<<(width+2*z+1)) | (suffix<<width) | rem
    return (x<<4)+width


def refs(trace):
    original=35751
    rows=[]
    for line in gzip.decompress(trace.read_bytes()).splitlines():
        v=list(map(int,line.split()));k=v.index(0,1);rows.append((v[0],v[k+1:-1]))
    source=sorted({j for _,hs in rows for j in hs if j<=original})
    indices={j:i for i,j in enumerate(source+[i for i,_ in rows])}
    return len(source),[sorted(set(indices[j] for j in hs)) for _,hs in rows]


def blocks(parents,group):
    result=[]
    for a in range(0,len(parents),group):
        member={}
        for k,hs in enumerate(parents[a:a+group]):
            for j in hs:member[j]=member.get(j,0)|(1<<k)
        ids=sorted(member);result.append((ids,[member[j] for j in ids]))
    return result


def rotated(mask,prev,width):
    pos=(prev&-prev).bit_length()-1 if prev else 0
    return ((mask>>pos)|(mask<<(width-pos)))% (1<<width)


def generate(trace,out,group):
    base,parents=refs(trace); groups=blocks(parents,group)
    frequency=Counter(); symbols=[]
    for ids,masks in groups:
        packed=[rotated(m,p,group) for m,p in zip(masks,[0]+masks[:-1])]
        symbols.append(packed);frequency.update(packed)
    dictionary,tree=huffman(frequency)
    membership=[]
    for packed in symbols:
        word=1
        for m in reversed(packed):
            code,bits=dictionary[m];word=(word<<bits)|code
        membership.append(word)
    union=[rice(ids) for ids,m in groups]
    template=Path(__file__).with_name('Parents.lean.in').read_text()
    substitutions={'MASKTREE':hex(tree),'MAXRICE':str(max(map(lambda e:len(e[0]),groups))),
                   'LEVELS':str(max(p[1] for p in dictionary.values())+1),'GROUP':str(group),
                   'BASEROWS':str(base),'MASKMOD':str(1<<group)}
    for a,b in substitutions.items():template=template.replace(a,b)
    out.write_text(table('setUnions',union)+table('memberships',membership)+template)
    return dict(source_bytes=out.stat().st_size,sha256=sha256(out.read_bytes()).hexdigest(),group=group,
                input_clauses=base,learned=len(parents),total_parent_refs=sum(map(len,parents)),
                distinct_block_refs=sum(len(x) for x,m in groups),dictionary_symbols=len(dictionary),
                mask_depth=max(p[1] for p in dictionary.values()),relative_membership_bytes=len(table('memberships',membership).encode()),
                union_bytes=len(table('setUnions',union).encode()))
if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('trace',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--group',type=int,choices=(4,6,8),default=8)
    a=p.parse_args();print(json.dumps(generate(a.trace,a.out,a.group),indent=2))
