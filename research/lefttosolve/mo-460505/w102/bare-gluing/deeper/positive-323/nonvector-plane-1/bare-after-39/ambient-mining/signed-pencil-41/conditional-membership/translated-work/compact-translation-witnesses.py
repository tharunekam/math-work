"""Prune a discovery transcript to the chronological line implications needed by its terminal."""
from array import array
from collections import defaultdict, deque
import json
import struct
from pathlib import Path
import sys

N=2187


def add(x,y):
    return sum((x//(3**k)+y//(3**k))%3*(3**k) for k in range(7))


def compact(row, ids, flags):
    edges=row["steps"]
    graph=defaultdict(list)
    needed_keys=set()
    for i,(f,x,y,z,e,t) in enumerate(edges):
        u,v=ids[f*N+y],ids[f*N+z]
        graph[u].append((v,i))
        graph[v].append((u,i))
        needed_keys.update((u,v,ids[f*N+x]))
    bare={}
    for k,v in zip(ids,flags):
        if v:
            assert bare.setdefault(k,v)==v
    def path(k,v,cut):
        queue=deque([k])
        before={k:None}
        while queue:
            j=queue.popleft()
            if bare.get(j)==v:
                ret=[]
                while j!=k:
                    j,e=before[j]
                    ret.append(e)
                return ret
            for h,i in graph[j]:
                if i<cut and h not in before:
                    before[h]=(j,i);queue.append(h)
        return None
    full=len(edges)
    claims=[(ids[cell],bit) for cell,bit in row["required_claims"]]
    stack=[]
    for k,flag in claims:
        trace=path(k,flag,full)
        assert trace is not None
        stack.extend(trace)
    used=set()
    while stack:
        i=stack.pop()
        if i in used:
            continue
        used.add(i)
        f,x,*_=edges[i]
        trace=path(ids[f*N+x],1,i)
        assert trace is not None
        stack.extend(trace)
    return {"assumption":row["assumption"],"translated_planes":row["translated_planes"],"steps":[edges[i] for i in sorted(used)],"full_merges":full,"additional_members":row["additional_members"]}


def main():
    base,dest=map(Path,sys.argv[1:3])
    totals=list(map(int,sys.argv[3:]))
    ids=array("I");ids.frombytes((base/"export.groups").read_bytes())
    if sys.byteorder!="little": ids.byteswap()
    flags=(base/"physical-6118.bin").read_bytes()
    src={"flags_sha256":"6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea","classes_sha256":"ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93","rows":[]}
    for t in totals:
        row=json.loads((base/f"verified-root-{t}.json").read_text())
        if row.get("open"):
            src["rows"].append(row)
        else:
            row["steps"]=list(struct.iter_unpack("<6H",(base/f"trace-{t}.bin").read_bytes()))
            src["rows"].append(compact(row,ids,flags))
    dest.write_text(json.dumps(src,separators=(",",":"))+"\n")

if __name__=="__main__":
    main()
