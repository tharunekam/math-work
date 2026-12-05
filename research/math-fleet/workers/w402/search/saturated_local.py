"""Remove degree and square advice, then independently validate every decoded transition."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path

from audit_geodesic import inspect_certificate
from compact_advice import Bits, edge, expand_path
from compact_local import compress, read_graph, render_compact, value
from pack_ring import digits, encode_row
from paged_local import pack_page_sources
from stream_certificate import CheckedRows, Reader, verify_archive


class Fields:
    def __init__(self, bits):
        self.bits = bits
        self.used = 0

    def take(self, width):
        ans = self.bits % (1 << width)
        self.bits >>= width
        self.used += width
        return ans

    def variable(self):
        if self.bits == 0:
            raise ValueError("missing variable field")
        width = (self.bits & -self.bits).bit_length()-1
        if width >= 64:
            raise ValueError("rank exceeds the Lean witness decoder")
        self.take(width+1)
        return (1 << width) + self.take(width)-1


def row_neighbors(n,edges):
    result = [set() for _ in range(n+1)]
    for u,v in edges:
        result[u].add(v)
        result[v].add(u)
    return result


def forced(old,u,v):
    nu, nv = sorted(old[u] | {v}), sorted(old[v] | {u})
    for center,ns in ((u,nu),(v,nv)):
        if center < 2 and len(ns)>=3:
            return {"crowd":[center,*ns[:3]]}
    for center,ns in ((u,nu),(v,nv)):
        if len(ns)>=4 and ns[0]<2:
            return {"full_neighbor":[ns[0],center,*ns[:4]]}
    for a in sorted(old[u]-{v}):
        for b in sorted(old[v]-{u}):
            if b in old[a]:
                return [u,a,b,v]
    return None


def consume_legacy(fields,tag):
    if tag in (0,1,2,3):
        fields.variable()
    elif tag == 4:
        fields.variable()
        k = fields.take(5)
        fields.take(5*fields.take(k).bit_count())
    elif tag in (5,7):
        fields.take(1 if tag == 5 else 5)
    elif tag == 6:
        fields.take(5)
        fields.variable()


def admits_closing_cycle(old, pivot, last, length):
    """Decide whether the added edge closes a simple cycle of the given order."""
    if last >= len(old) - 1 or len(old) - 1 < length or not old[last]:
        return False
    layers = [{last}]
    for _ in range(length - 2):
        previous = layers[-1]
        layers.append({v for v in range(len(old) - 1) if v != last and old[v] & previous})

    def visit(vertex, left, seen):
        if left == 0:
            return last in old[vertex]
        possible = (old[vertex] & layers[left]) - seen - {last}
        return any(visit(v, left - 1, seen | {v}) for v in possible)

    return visit(pivot, length - 2, {pivot})


def encode_saturated(index,row,summary,*,omit_cycle_ranks=False,automatic_cycles=False):
    n,edges,pivot,seen,actions=row
    original=value(encode_row(index,row,local=True))
    length=12+5*len(seen)+n*(n-1)//2
    bits=Bits()
    bits.put(original % (1 << length),length)
    source=Fields(original >> length)
    old=row_neighbors(n,edges)
    codes={1:(0,1), 4:(1,3), 2:(3,3), 3:(5,3), 6:(7,3)}
    for j,act in enumerate(actions):
        if j==pivot or j in seen:
            assert act is None
            continue
        tag=source.take(3)
        payload=source.bits
        start=source.used
        consume_legacy(source,tag)
        width=source.used-start
        known=forced(old,pivot,j)
        if known is None:
            if tag not in codes:
                raise ValueError(f"missing forced action at row {index}, branch {j}")
            if automatic_cycles:
                if tag in (1, 2) or (tag == 6 and any(
                        admits_closing_cycle(old, pivot, j, length) for length in (8, 16))):
                    summary["implicit_closing_cycle"] += 1
                    continue
                code,ncode={3:(0,1), 4:(1,2), 6:(3,2)}[tag]
            else:
                code,ncode=codes[tag]
            bits.put(code,ncode)
            if not (omit_cycle_ranks and tag in (1,2)):
                bits.put(payload % (1 << width),width)
            summary["residual_"+str(tag)]+=1
        else:
            kind="square" if isinstance(known,list) else next(iter(known))
            summary["forced_"+kind]+=1
    if source.bits:
        raise ValueError("unconsumed original witness bits")
    return digits(bits.value)


def decode_compact(index,text,basis,bound):
    header=Fields(value(text))
    n,pivot,count=header.take(5),header.take(5),header.take(2)
    seen=[header.take(5) for _ in range(count)]
    mask,bits=read_graph(header.bits,n*(n-1)//2,basis)
    graph={(a,b) for a in range(n) for b in range(a) if mask>>(a*(a-1)//2+b)&1}
    old=row_neighbors(n,graph)
    fields=Fields(bits)
    acts=[]
    for j in range(n+(n<bound)):
        if j==pivot or j in seen:
            acts.append(None)
            continue
        known=forced(old,pivot,j)
        if known is not None:
            acts.append(known)
            continue
        if fields.take(1)==0:
            act=expand_path(graph,pivot,j,n,8,fields.variable())
        else:
            tag=fields.take(2)
            if tag==0:
                child=index-1-fields.variable()
                size=fields.take(5)
                mask=fields.take(size)
                act={"row":child,"labels":[fields.take(5) if mask>>k&1 else k for k in range(size)]}
            elif tag==1:
                act=expand_path(graph,pivot,j,n,16,fields.variable())
            elif tag==2:
                act=index-1-fields.variable()
            else:
                length=fields.take(5)
                act={"route":expand_path(graph|{edge(pivot,j)},0,1,max(n,j+1),length,fields.variable())}
        acts.append(act)
    if fields.bits:
        raise ValueError("unconsumed residual advice")
    return [n,sorted(graph),pivot,seen,acts]


def generate(archive,destination):
    original=verify_archive(archive)
    summary=Counter()
    with gzip.open(archive,"rt") as stream:
        reader=Reader(stream)
        header=reader.header
        payload=[encode_saturated(i,row,summary) for i,row in enumerate(reader)]
    bases,compact=compress(payload)
    def recovered():
        for i,cell in enumerate(compact):
            yield decode_compact(i,cell,bases[i//32],header["bound"])
    rows=CheckedRows(recovered())
    try:
        audit=inspect_certificate({**header,"rows":rows})
    finally:
        rows.metadata.cache_clear()
    assert all(original[k]==v for k,v in audit.items() if k!="witnesses")
    src=render_compact(header,bases,compact,"SaturatedLocal","decodeSaturatedCell")
    total,src=pack_page_sources(src)
    assert total==audit["rows"]
    raw=src.encode()
    dest=gzip.compress(raw,compresslevel=6,mtime=0) if destination.suffix==".gz" else raw
    staged=destination.with_name(destination.name+".tmp")
    staged.write_bytes(dest)
    staged.replace(destination)
    return {"input_sha256":original["sha256"],"recovered":audit,"advice":dict(sorted(summary.items())),
            "source_bytes":len(raw),"source_sha256":hashlib.sha256(raw).hexdigest()}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("destination",type=Path)
    args=parser.parse_args()
    print(json.dumps(generate(args.archive,args.destination),sort_keys=True))
