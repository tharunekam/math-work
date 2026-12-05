"""Verify a canonical positive AP preorder independently by reconstructing every open branch from signed original clauses."""
from array import array
from hashlib import sha256
import json
from pathlib import Path
import sys

def source_verifier(source):
    data=source.read_bytes()
    if sha256(data).hexdigest()!='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729':
        raise ValueError('wrong original formula')
    rows=[tuple(map(int,s.split()[:-1])) for s in data.decode().splitlines()[1:]]
    bit=[1<<i for i in range(278)]
    triples=[[0]*278 for _ in bit];pairs=[0]*278;units=0;edges=[];masks=[]
    for row in rows:
        if row[0]>0:
            cells=tuple(v-1 for v in row)
            assert all(v>=0 for v in cells) and cells==tuple(sorted(cells))
            edges.append(cells);masks.append(sum(bit[v] for v in cells))
        else:
            cells=tuple(-v-1 for v in row)
            if len(cells)==1:units|=bit[cells[0]]
            elif len(cells)==2:
                a,b=cells;pairs[a]|=bit[b];pairs[b]|=bit[a]
            else:
                assert len(cells)==3
                for i in range(3):
                    for j in range(3):
                        if i!=j:triples[cells[i]][cells[j]]|=bit[cells[3-i-j]]
    assert len(edges)==2279
    def verify(raw,guard):
        words=array('H');words.frombytes(raw)
        if sys.byteorder!='little':words.byteswap()
        cursor=0;stats=[0,0,0];maxdepth=0;reds=[]
        def paint(blue,x):
            if blue&bit[x]:raise ValueError('red forbidden at '+str(x))
            result=blue|pairs[x]
            for y in reds:result|=triples[x][y]
            return result
        def consume(rmask,blue,depth):
            nonlocal cursor,maxdepth
            if cursor>=len(words):raise ValueError('truncated proof')
            k=words[cursor]-1;cursor+=1
            if not 0<=k<len(edges) or rmask&masks[k]:raise ValueError('selected row already hit')
            maxdepth=max(maxdepth,depth);children=0
            for x in edges[k]:
                if not blue&bit[x]:
                    nz=paint(blue,x);reds.append(x);consume(rmask|bit[x],nz,depth+1);reds.pop()
                    blue|=bit[x];children+=1
            stats[min(children,2)]+=1
        blue=units;rmask=0
        for v in guard:
            if v<0:blue|=bit[-v-1]
        for v in guard:
            if v>0:
                x=v-1;blue=paint(blue,x);rmask|=bit[x];reds.append(x)
        consume(rmask,blue,0)
        if cursor!=len(words):raise ValueError('trailing proof')
        return dict(nodes=cursor,conflicts=stats[0],forced=stats[1],branch=stats[2],maxdepth=maxdepth)
    return verify
if __name__=='__main__':
    src,proof,guard=sys.argv[1:]
    raw=Path(proof).read_bytes();g=json.loads(guard)
    print(json.dumps({'guard':g,'raw_sha256':sha256(raw).hexdigest(),'replay':source_verifier(Path(src))(raw,g)}))
