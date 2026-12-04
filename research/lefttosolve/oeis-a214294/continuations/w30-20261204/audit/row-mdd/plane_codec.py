"""Reorder layered MDD children into local integer planes and audit round trips."""
from collections import defaultdict
from pathlib import Path
import sys,zlib,bz2,lzma,hashlib,json
from verify_row_mdd import Input
from certify_caps import varint
from budget_witness import read

def unpack(p):
    b=zlib.decompress(p.read_bytes());magic=b[:4]
    if magic==b'WCF1':
        h,B,n,l,front=read(b);return n,l,[x for a in front for x in a]
    assert magic in (b'CAP2',b'CAP1',b'IFC1')
    rd=Input(b[4:]);ll=rd.nat();part=Input(rd.b[rd.i:rd.i+ll]);rd.i+=ll
    n=part.nat();nodes=[None,None];lev=[0,0]
    for _ in range(n):
        m=part.byte();q=tuple(part.nat() if m>>k&1 else 0 for k in range(4))
        nodes.append(q);lev.append(1+max(lev[x] for x in q))
    part.end();roots=[]
    if magic==b'IFC1':roots=[rd.nat() for _ in range(4)]
    else:
        while rd.i<len(rd.b):roots.extend(rd.nat() for _ in range(rd.nat()))
    rd.end();return nodes,lev,roots

def zig(n):return 2*n if n>=0 else -2*n-1
def unzig(n):return n//2 if n%2==0 else -(n//2)-1

def planes(nodes,lev,roots,style):
    local={0:0,1:1};levels=defaultdict(list)
    for i in range(2,len(nodes)):levels[lev[i]].append(i)
    body=bytearray(b'PLN1');body.extend(varint(max(levels)))
    for l in range(1,max(levels)+1):
        categories=[[] for _ in range(16)]
        for n in levels[l]:
            cs=nodes[n];m=sum(1<<s for s,v in enumerate(cs) if v)
            categories[m].append((tuple(local[c] for c in cs if c),n))
        new=0
        for m,rows in enumerate(categories[1:],1):
            rows.sort();body.extend(varint(len(rows)))
            for _,k in rows:new+=1;local[k]=new
            if not rows:continue
            if style in ('plane','fixed','run'):
                for col in range(m.bit_count()):
                    last=0;pending=0
                    for row,_ in rows:
                        v=row[col]
                        if style=='fixed':body.extend(varint(v))
                        elif style=='plane':body.extend(varint(zig(v-last)))
                        elif last==v:pending+=1
                        else:
                            body.extend(varint(pending));body.extend(varint(zig(v-last)));pending=0
                        last=v
                    if style=='run':body.extend(varint(pending))
            elif style=='row':
                prev=[0]*m.bit_count()
                for row,n in rows:
                    dif=sum(1<<j for j,v in enumerate(row) if v!=prev[j])
                    body.append(dif)
                    for j,v in enumerate(row):
                        if dif>>j&1:body.extend(varint(zig(v-prev[j])))
                    prev=row
    body.extend(varint(len(roots)))
    for root in roots:
        body.extend(varint(lev[root]));body.extend(varint(local[root]))
    return bytes(body)

def dec(raw,style):
    assert raw[:4]==b'PLN1' and style in ('plane','fixed','run','row')
    r=Input(raw[4:]);H=r.nat();assert 1<=H<=33
    levels=[[0,1]];nodes=[None,None];lev=[0,0]
    for l in range(1,H+1):
        prior=levels[-1];cur=[0]
        for m in range(1,16):
            n=r.nat();assert n<=len(raw)
            if not n:continue
            arity=m.bit_count();vectors=[[0]*arity for _ in range(n)]
            if style in ('plane','fixed','run'):
                for j in range(arity):
                    if style=='run':
                        i=0;v=0
                        while True:
                            copies=r.nat()
                            for _ in range(copies):vectors[i][j]=v;i+=1
                            if i==n:break
                            v+=unzig(r.nat());vectors[i][j]=v;i+=1
                    else:
                        v=0
                        for i in range(n):
                            x=r.nat();v=v+unzig(x) if style=='plane' else x;vectors[i][j]=v
            else:
                prev=[0]*arity
                for row in vectors:
                    dif=r.byte()
                    for j in range(arity):
                        row[j]=prev[j]+(unzig(r.nat()) if dif>>j&1 else 0)
                    prev=row
            assert all(vectors[i-1]<vectors[i] for i in range(1,n))
            for vector in vectors:
                assert all(1<=c<len(prior) for c in vector)
                it=iter(vector);q=tuple(prior[next(it)] if m>>j&1 else 0 for j in range(4))
                assert all(bool(m>>j&1)==bool(c) for j,c in enumerate(q))
                cur.append(len(nodes));nodes.append(q);lev.append(l)
        levels.append(cur)
    roots=[levels[r.nat()][r.nat()] for _ in range(r.nat())];r.end();return nodes,lev,roots

def names(nodes,rs):
    n=[bytes(32),bytes([1])*32]
    for qs in nodes[2:]:n.append(hashlib.sha256(b''.join(n[x] for x in qs)).digest())
    return [n[x] for x in rs]
def main():
    p,out=map(Path,sys.argv[1:]);n,l,rs=unpack(p);expected=names(n,rs);stats=[]
    for style in ('plane','fixed','run','row'):
        b=planes(n,l,rs,style);new,_,roots=dec(b,style);assert names(new,roots)==expected
        s=dict(style=style,raw=len(b),zlib=len(zlib.compress(b,9)),bzip=len(bz2.compress(b,9)),
               lzma=len(lzma.compress(b,preset=6)))
        stats.append(s);print(json.dumps(s),flush=True)
    out.write_text(json.dumps(stats,indent=2)+'\n')
if __name__=='__main__':main()
