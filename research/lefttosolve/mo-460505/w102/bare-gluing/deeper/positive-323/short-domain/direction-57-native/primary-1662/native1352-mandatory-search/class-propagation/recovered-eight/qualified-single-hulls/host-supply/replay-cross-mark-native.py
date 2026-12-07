"""Recompute signed lines and dynamic incidence transports against the physical native table."""
import argparse,array,base64,collections,hashlib,json,struct,sys,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
N=2187
def sha(data):return hashlib.sha256(data).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("geometry","rows","hypotheses","tsv","out"):p.add_argument(name,type=Path)
    a=p.parse_args()
    g=SourceFileLoader("direct",str(a.geometry/"verify-short-companion-pairs.py")).load_module()
    raw=(a.geometry/"classes-1352.u32").read_bytes();flags=(a.geometry/"physical-1352-saturated.u8").read_bytes()
    assert sha(raw)=="76ebfc25d49f67978013a77db9b5e7d4541c1d9038ec93eda69abd203929efa4" and sha(flags)=="155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9"
    labels=array.array("I");labels.frombytes(raw)
    if sys.byteorder!="little":labels.byteswap()
    fixed=dict(tuple(map(int,l.split())) for l in (a.geometry/"known.tsv").read_text().splitlines());assert len(fixed)==119
    table=a.rows.read_bytes();assert sha(table)=="1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
    expected={}
    for line in a.hypotheses.read_bytes().splitlines():
        ix,n,*ks=map(int,line.split());assert n==len(set(ks)) and ix not in expected and ix//8192 not in {7,19}
        expected[ix]=ks
    rows={}
    for m,j,*cs in struct.iter_unpack("<BH26H",table):
        ix=8192*m+j
        if ix in expected:
            cells=dict(zip(cs[::2],cs[1::2]));assert len(cells)==13
            targets={q:s for q,s in cells.items() if fixed.get(q)!=s}
            actual={}
            for k in expected[ix]:
                assert not(set(actual) & set(g.signs(k))); actual.update(g.signs(k))
            assert actual==targets
            signed=dict(fixed)
            for q,s in cells.items():
                assert signed.get(q,s)==s;signed[q]=s
            rows[ix]=signed
    assert rows.keys()==expected.keys()
    seen=[];proofs={};hist=collections.Counter();counts=collections.Counter()
    for line in a.tsv.read_bytes().splitlines():
        rec=iter(line.split());ix,nc,gains=map(int,(next(rec),next(rec),next(rec)))
        typ=next(rec).decode();assert ix in expected and ix not in seen;seen.append(ix);hist[typ]+=1
        counts["edge_attempts"]+=nc;counts["new_positive_incidences_on_unresolved_cases"]+=gains
        if typ=="U":
            assert next(rec,None) is None
            continue
        def take(n):return [int(next(rec)) for _ in range(n)]
        if typ=="E":p,e=take(2);terminal=["opposite",p,e]
        else:
            assert typ=="C";m=int(next(rec));points=take(28)
            assert len(set(points))==28 and all(v//N==m for v in points);terminal=["capacity",m,points]
        groups={}
        def root(v):
            path=[]
            while v in groups:path.append(v);v=groups[v]
            for x in path:groups[x]=v
            return v
        signed=rows[ix];operations=[]
        for _ in range(int(next(rec))):
            m,x,y,z,s,src=take(6)
            assert 0<=m<3481 and all(0<=q<N for q in (x,y,z)) and len({x,y,z})==3
            assert flags[src]==1 and root(labels[src])==root(labels[m*N+x])
            assert g.add(g.add(x,y),z)==s
            assert all(signed.get(q)==s for q in (g.ax(x,y),g.ax(x,z),g.ax(y,z)))
            u,v=root(labels[m*N+y]),root(labels[m*N+z])
            if u!=v:groups[v]=u
            operations.append([m,x,y,z,s,src])
        assert next(rec,None) is None
        if typ=="E":
            assert flags[p]==1 and flags[e]==2 and root(labels[p])==root(labels[e])
        else:
            positives={root(labels[v]) for v,s in enumerate(flags) if s==1}
            assert all(root(labels[v]) in positives for v in points)
        proofs[ix]=[terminal,operations];counts["verified_links"]+=len(operations)
    assert seen==list(expected)
    raw=a.tsv.read_bytes();out=dict(condition="Native7#1352 and the one additional listed native model",hypotheses_sha256=sha(a.hypotheses.read_bytes()),all_cases=len(seen),outcomes=dict(hist),counts=dict(counts),verified_obstructions=proofs,
        raw_outcomes_sha256=sha(raw),raw_outcomes_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode(),
        selected_native_hypotheses=a.hypotheses.read_text().splitlines())
    a.out.write_text(json.dumps(out,separators=(",",":"))+"\n")
    print(len(seen),hist,counts)
if __name__=="__main__":main()
