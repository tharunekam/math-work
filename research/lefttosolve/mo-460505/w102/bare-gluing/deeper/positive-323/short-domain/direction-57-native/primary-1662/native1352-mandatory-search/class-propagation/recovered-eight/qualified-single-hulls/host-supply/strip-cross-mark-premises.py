"""Identify finite cross-plane obstructions that already follow on original specimen 323.

Only the physical sites and signed lines actually occurring in a checked donor
certificate are retained. Every recorded successful inference has a literal trace.
"""
import argparse
import array
import base64
import collections
import hashlib
import itertools
import json
import sys
import zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader

N = 2187

def solve(lines, sites, signs, flags, labels, geom):
    inside, outside = {v for v in sites if flags[v] == 1}, {v for v in sites if flags[v] == 2}
    evidence = []
    while True:
        before = len(inside) + len(outside)
        for sign, cellset in ((1,inside), (2,outside)):
            reps = {labels[v]:v for v in sorted(cellset)}
            for v in sorted(sites-cellset):
                source = reps.get(labels[v])
                if source is not None:
                    cellset.add(v)
                    evidence.append(["class",sign,source,v])
        for k,m,points in lines:
            if k not in signs:continue
            for y,z,x in itertools.permutations(points):
                if y not in inside:continue
                for sign,cellset in ((1,inside),(2,outside)):
                    if z in cellset and x not in cellset:
                        cellset.add(x)
                        evidence.append(["line",sign,y,z,x,k])
        collision = inside & outside
        if collision:
            return evidence, ["opposite", min(collision)]
        grouped = collections.defaultdict(list)
        for v in sorted(inside):
            grouped[v//N].append(v)
        for mark,vs in grouped.items():
            if len(vs)>27:
                return evidence, ["capacity", mark, vs[:28]]
        if before == len(inside)+len(outside):
            return None

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("geometry","bare_dir","original_classes","original_signed","out"):
        p.add_argument(name,type=Path)
    p.add_argument("--model-proofs",type=Path,nargs="*",default=[])
    args=p.parse_args()
    geom=SourceFileLoader("bare",str(args.geometry/"verify-short-companion-pairs.py")).load_module()
    flags=geom.bare(args.bare_dir)
    raw=args.original_classes.read_bytes(); assert geom.digest(raw)=="00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981"
    labels=array.array("I");labels.frombytes(raw)
    if sys.byteorder!="little":labels.byteswap()
    original=dict(tuple(map(int,l.split())) for l in args.original_signed.read_text().splitlines())
    assert len(original)==109 and geom.digest(args.original_signed.read_bytes())=="797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635"
    out=[];attempts=0
    def proofs():
        for f in sorted((args.geometry/"host-supply/global-long").glob("mark-*.verified.json")):
            receipt=json.loads(f.read_bytes())
            blob=zlib.decompress(base64.b64decode(receipt["proof_zlib_base64"]))
            assert hashlib.sha256(blob).hexdigest()==receipt["proof_sha256"]
            yield "scalar",json.loads(blob)
        for f in args.model_proofs:
            yield "native",json.loads(f.read_bytes())["verified_obstructions"]
    for kind, rows in proofs():
        for key,(terminal,edges) in rows.items():
            attempts+=1;key=int(key)
            sites=set(terminal[1:] if terminal[0] in {"exterior","opposite"} else terminal[2])
            lines=[];original_keys=set()
            for m,x,y,z,t,src in edges:
                axes={geom.ax(x,y),geom.ax(y,z),geom.ax(x,z)}
                assert len({x,y,z})==3 and geom.add(geom.add(x,y),z)==t
                k=min(axes)*N+t;pts=tuple(m*N+w for w in (x,y,z));sites.update([*pts,src])
                lines.append((k,m,pts))
                if all(original.get(d)==t for d in axes):original_keys.add(k)
            extra=sorted({k for k,m,pts in lines}-original_keys)
            result=solve(lines,sites,set(extra)|original_keys,flags,labels,geom)
            if result is None:continue
            reduced=set(extra)
            for k in extra:
                candidate=reduced-{k};trial=solve(lines,sites,candidate|original_keys,flags,labels,geom)
                if trial is not None:reduced,result=candidate,trial
            assert reduced, "bare data alone gave a complete contradiction"
            ops,end=result
            out.append(dict(source_kind=kind,source_root=key,literals=sorted(reduced),marks=sorted({m for _,m,_ in lines}),
                positive_seeds=sorted(v for v in sites if flags[v]==1),
                exterior_seeds=sorted(v for v in sites if flags[v]==2),operations=ops,terminal=end))
    data=dict(bare_physical_sha256=geom.digest(flags),bare_classes_sha256=geom.digest(raw),
              source_obstructions=attempts,unconditional_signed_clauses=out)
    args.out.write_text(json.dumps(data,separators=(",",":"))+"\n")
    print(attempts,len(out),dict(collections.Counter(len(r["literals"]) for r in out)))
if __name__=="__main__":
    main()
