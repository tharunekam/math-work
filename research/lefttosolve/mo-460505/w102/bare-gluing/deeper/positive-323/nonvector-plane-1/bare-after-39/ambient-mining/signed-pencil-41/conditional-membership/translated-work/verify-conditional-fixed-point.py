"""Replay every physical join, prove conditional closure is saturated, and run the pinned triangle test."""
import argparse
from array import array
import ast
import collections
import hashlib
import itertools
import json
from pathlib import Path
import struct
import sys

N = 2187
BASE_FLAGS = "6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea"
BASE_CLASSES = "ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93"
SOURCE = "0553b827175f20e9e4bdc7a508a6f27cead6ea6b"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def plus_digits(a,b):
    t,p=0,1
    for _ in range(7):
        a,x=divmod(a,3);b,y=divmod(b,3)
        t+=((x+y)%3)*p;p*=3
    return t


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base",type=Path)
    parser.add_argument("matcher",type=Path)
    parser.add_argument("matcher_sha256")
    parser.add_argument("totals",type=int,nargs="+")
    args=parser.parse_args()
    p=args.base
    source=args.matcher.read_bytes()
    assert digest(source)==args.matcher_sha256
    # The pinned module also imports the original high-memory producer.
    # Isolate its exact standalone geometric test without loading that producer.
    body=ast.parse(source).body
    nodes=[n for n in body if isinstance(n,ast.FunctionDef) and n.name=="check_translates"]
    assert len(nodes)==1
    namespace={"collections":collections,"itertools":itertools,"N":N}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(args.matcher),"exec"),namespace)
    matcher=namespace["check_translates"]

    flags=(p/"physical-6118.bin").read_bytes()
    raw=(p/"export.groups").read_bytes()
    assert digest(flags)==BASE_FLAGS and digest(raw)==BASE_CLASSES
    ids=array("I");assert ids.itemsize==4;ids.frombytes(raw);del raw
    if sys.byteorder!="little":ids.byteswap()
    assert len(flags)==len(ids)==N*3481
    bare=[i for i,v in enumerate(flags) if v==1]
    values=bytearray(len(flags))
    for key,v in zip(ids,flags):
        if v:
            values[key]|=v
            assert values[key]<3
    assert len(bare)==18225
    original=dict(tuple(map(int,r.split())) for r in (p/"native-initial.txt").read_text().splitlines())
    assert len(original)==109
    lo=[[plus_digits(a,b) for b in range(81)] for a in range(81)]
    def add(a,b):
        return lo[a%81][b%81]+81*lo[a//81][b//81]
    neg=[add(x,x) for x in range(N)]
    def sub(a,b):
        return add(a,neg[b])
    def axis(a,b):
        d=sub(a,b)
        return min(d,neg[d])

    for t in args.totals:
        trace=(p/f"trace-{t}.bin").read_bytes()
        moved=(p/f"points-{t}.bin").read_bytes()
        assert len(trace)%12==0 and len(moved)%4==0
        added=[x[0] for x in struct.iter_unpack("<I",moved)]
        assert len(set(added))==len(added)
        signs=dict(original)
        third=sub(t,41)
        arms={axis(0,41),axis(41,third),axis(third,0)}
        for d in arms:
            assert signs.setdefault(d,t)==t
        parent,status={},{}
        def root(k):
            r=k
            while r in parent:r=parent[r]
            while k!=r:
                old=parent[k];parent[k]=r;k=old
            return r
        def flag_class(k):
            r=root(k)
            return status.get(r,values[r])
        def flag(cell):
            return flag_class(ids[cell])
        appeared=set()
        for f,x,y,z,d,s in struct.iter_unpack("<6H",trace):
            assert f<3481 and max(x,y,z)<N and len({x,y,z})==3
            assert flag(f*N+x)==1
            assert d==axis(x,y) and signs[d]==s and signs[axis(x,z)]==s
            assert add(x,add(y,z))==s
            a,b=root(ids[f*N+y]),root(ids[f*N+z])
            assert a!=b
            appeared.update((ids[f*N+y],ids[f*N+z]))
            merged=flag_class(a)|flag_class(b)
            assert merged<3
            parent[b]=a;status[a]=merged

        # Check that every new point, and only a mathematically forced point, was exported.
        new_classes={k for k in appeared if values[k]==0 and flag_class(k)==1}
        assert sorted(added)==[c for c,k in enumerate(ids) if k in new_classes]
        # The original fixed ledger already incorporates all original lines through its
        # bare anchors. Independently verify every proposed signed line there, and all
        # original and proposed lines through each newly forced point.
        probes=0
        def saturated(c, dirs):
            nonlocal probes
            f,x=divmod(c,N)
            assert flag(c)==1
            for d in dirs:
                for off in (d,neg[d]):
                    y=add(x,off);z=sub(signs[d],add(x,y))
                    if y>=z:continue
                    probes+=1
                    assert root(ids[f*N+y])==root(ids[f*N+z])
        for c in bare:saturated(c,arms)
        for c in added:saturated(c,signs)
        result=matcher(bare,added,flag,signs,add,sub,axis)
        row={"assumption":[41,t],"open":not bool(result),"full_merges":len(trace)//12,"additional_members":len(added)}
        receipt={"source_commit":SOURCE,"signed_total":t,"physical_join_count":len(trace)//12,
                 "physical_trace_sha256":digest(trace),"new_point_list_sha256":digest(moved),
                 "forced_additional_memberships":len(added),"saturation_tests":probes,"matcher_sha256":args.matcher_sha256}
        if result:
            row.pop("open")
            record,claims=result
            row["translated_planes"]=record
            row["required_claims"]=claims
        (p/f"verified-root-{t}.json").write_text(json.dumps(row,separators=(",",":"))+"\n")
        (p/f"fixed-point-audit-{t}.json").write_text(json.dumps(receipt,separators=(",",":"))+"\n")
        print(t,"checked",row.get("open",False),"joins",len(trace)//12,"points",len(added),"terminal",None if not result else record,flush=True)


if __name__=="__main__":
    main()
