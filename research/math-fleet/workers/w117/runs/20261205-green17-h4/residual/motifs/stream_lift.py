"""Stream and audit a complete LRAT proof, including discharge of all geometric additions."""
import argparse
from array import array
from functools import lru_cache
import gzip
import json
import os
from pathlib import Path

from discharge import unit_chain
from lift_cases import consequences
from motif_catalogue import MotifCatalogue
from residual_rup import read_inputs


def extract(formula,cube,proof,spool):
    base=list(formula)+[(v,) for v in cube]
    limit=len(base)
    offsets=array("Q",[0])*(limit+1)
    with proof.open("rb") as f:
        while True:
            pos=f.tell()
            row=f.readline()
            if not row:
                raise ValueError("no final empty clause")
            fields=row.split(None,2)
            if len(fields)<3 or fields[0]==b"c" or fields[1]==b"d":
                continue
            number=int(fields[0])
            if number>=len(offsets):
                offsets.extend(array("Q",[0])*(number+1-len(offsets)))
            assert number>limit and not offsets[number]
            offsets[number]=pos+1
            if fields[1]==b"0":
                last=number
                break
        def raw(i):
            assert offsets[i]>0
            f.seek(offsets[i]-1)
            return f.readline()
        def rowparts(i):
            a=list(map(int,raw(i).split()))
            assert a[0]==i and a[-1]==0
            cut=a.index(0,1)
            return a[1:cut],a[cut+1:-1]
        needed=bytearray(len(offsets))
        needed[last]=1
        for i in range(last,limit,-1):
            if needed[i]:
                for h in rowparts(i)[1]:
                    assert 0<h<i
                    if h>limit:
                        needed[h]=1
        @lru_cache(maxsize=4096)
        def learned(i):
            r=raw(i).split(b" 0 ",1)[0]
            return tuple(map(int,r.split()[1:]))
        remap=array("I",[0])*len(offsets)
        prefix=set()
        count=0
        with spool.open("w") as stream:
            for i in range(limit+1,last+1):
                if not needed[i]:
                    continue
                c,hs=rowparts(i)
                truth={-v for v in c}
                assert not any(-v in truth for v in truth)
                reduced=[]
                for h in hs:
                    cl=base[h-1] if h<=limit else learned(h)
                    if any(v in truth for v in cl):
                        continue
                    left=[v for v in cl if -v not in truth]
                    assert len(left)<=1
                    h2=h if h<=limit else remap[h]
                    assert h2
                    reduced.append(h2)
                    if h<=len(formula):
                        prefix.add(h)
                    if not left:
                        break
                    truth.add(left[0])
                else:
                    raise ValueError("invalid LRAT hints")
                count+=1
                remap[i]=limit+count
                stream.write(json.dumps([c,reduced],separators=(",",":"))+"\n")
    return prefix,count


def assemble(root,factsdir,k,proof,out):
    base,ledger,left=read_inputs(root/"inputs")
    assert k in left
    assemble_guard(base, ledger[k]["cube"], {"ledger_index": k}, root, factsdir, proof, out)


def assemble_guard(base, cube, identity, root, factsdir, proof, out):
    """Discharge the extra premises and bind the result to the caller's original signed guard."""
    if {"cube", "steps", "original_clauses"} & identity.keys():
        raise ValueError("reserved identity key")
    facts=consequences(base,factsdir)
    motifs=MotifCatalogue(root)
    n,g=len(base),len(cube)
    m=n+len(facts)
    formula=base+[tuple(c) for c,_ in facts]+motifs.clauses
    total=len(formula)
    spool=out.with_suffix(".jsonl")
    used,scount=extract(formula,cube,proof,spool)
    print("trimmed",scount,"solver rows, additions referenced",len([h for h in used if h>n]),flush=True)
    slots={}
    original=list(base)+[(v,) for v in cube]
    boundary=len(original)
    temp=out.with_suffix(".part")
    with temp.open("wb") as fd, gzip.GzipFile(fileobj=fd,mode="wb",mtime=0,compresslevel=4) as sink:
        header={**identity,"cube":cube,"original_clauses":n}
        sink.write((json.dumps(header,separators=(",",":"))[:-1]+',"steps":[').encode())
        def append(c,hs):
            assert unit_chain(original,c,hs,False)==hs
            if len(original)>boundary:
                sink.write(b",")
            sink.write(json.dumps([c,hs],separators=(",",":")).encode())
            original.append(array("h",c))
        for h in sorted(x for x in used if x>n):
            if h<=m:
                cl,hints=facts[h-n-1]
                append(cl,hints)
            else:
                offset=len(original)-n
                for cl,hints in motifs.original_proof(h-m-1):
                    append(cl,[v if v<=n else v+offset for v in hints])
            slots[h]=len(original)
        pref=len(original)-boundary
        def source(h):
            if h<=n:return h
            if h<=total:return slots[h]
            if h<=total+g:return n+h-total
            return n+g+pref+h-total-g
        with spool.open() as rows:
            for line in rows:
                c,hs=json.loads(line)
                append(c,[source(h) for h in hs])
        assert len(original[-1])==0
        sink.write(b"]}\n")
    os.replace(temp,out)
    # The fully checked gzip contains each row of the temporary solver stream.
    spool.unlink()
    print("accepted original case",identity,"original replay steps",len(original)-boundary,
          "translated pattern premises",sum(h>m for h in used),"output",out,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("root",type=Path)
    p.add_argument("facts",type=Path)
    p.add_argument("index",type=int)
    p.add_argument("proof",type=Path)
    p.add_argument("out",type=Path)
    a=p.parse_args()
    assemble(a.root,a.facts,a.index,a.proof,a.out)
