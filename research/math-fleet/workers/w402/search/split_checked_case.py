"""Split a saturated certificate into ordinary independently compiled Lean interval proofs.

The case data imports the original graph-theoretic checker. Its final module exposes
the same graph theorem as the unsplit file, including the root placement check.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re


def generate(source,output,rows_per_module=32,rows_per_check=4):
    if not 0 < rows_per_check <= rows_per_module:
        raise ValueError("invalid row grouping")
    raw=gzip.decompress(source.read_bytes()) if source.suffix==".gz" else source.read_bytes()
    text=raw.decode()
    ns=re.search(r"^namespace (W402\.\w+)$",text,re.M).group(1)
    stem=ns.split(".")[-1]
    data=stem+"Data"
    root=text.index("private theorem allRows")
    total=int(re.match(r"private theorem allRows \(i : Fin (\d+)\)",text[root:]).group(1))
    if not any(f"import {module}\n" in text for module in ("SaturatedLocal", "RanklessLocal")):
        raise ValueError("unrecognized graph witness encoding")
    header=text[:text.index("private theorem eightBlocks")].rstrip()
    for keyword,decl in [("def","db"),("def","witness"),("def","guard"),
                         ("abbrev","Good"),("abbrev","Segment"),("theorem","append")]:
        anchor=f"private {keyword} {decl} "
        if header.count(anchor)!=1:raise ValueError("missing "+anchor)
        header=header.replace(anchor,f"{keyword} {decl} ",1)
    output.mkdir(parents=True,exist_ok=True)
    def write(module,content):
        (output/(module+".lean")).write_text(content)
    write(data,header+"\n\nend "+ns+"\n")
    shards=[]
    def assemble(names):
        if len(names)==1:return names[0]
        k=len(names)//2
        return "(append "+assemble(names[:k])+" "+assemble(names[k:])+")"
    for lo in range(0,total,rows_per_module):
        hi=min(total,lo+rows_per_module)
        module=f"{stem}Rows{lo:05d}"
        part=f"valid{lo}to{hi}"
        lines=["import "+data,"","namespace "+ns,""]
        pieces=[]
        for start in range(lo,hi,rows_per_check):
            end=min(hi,start+rows_per_check)
            theorem=f"rowBlock{start}"
            lines+=["set_option maxRecDepth 100000 in","set_option maxHeartbeats 0 in",
                    f"private theorem {theorem} : Segment {start} {end-start} := by",
                    "  decide +kernel",""]
            pieces.append(theorem)
        lines += [f"theorem {part} : Segment {lo} {hi-lo} :=","  "+assemble(pieces),"",
                  "#print axioms "+part,"","end "+ns,""]
        write(module,"\n".join(lines))
        shards.append((module,part))
    final=stem
    suffix=text[root:]
    suffix,n=re.subn(r"(?s)(private theorem allRows .*? := by\n)  simpa using [^\n]+ i",
                     r"\g<1>  simpa using "+assemble([q for _,q in shards])+" i",suffix,count=1)
    if n!=1:raise ValueError("unrecognized proof of global coverage")
    marker="end "+ns
    if suffix.count(marker)!=1:raise ValueError("incorrect final namespace")
    suffix=suffix.replace(marker,"#print axioms complete\n\n"+marker)
    write(final,"\n".join(["import "+m for m,_ in shards]+["","namespace "+ns,"","open SimpleGraph","",suffix]))
    manifest={"case":ns,"source_sha256":hashlib.sha256(raw).hexdigest(),"rows":total,
              "rows_per_module":rows_per_module,"rows_per_check":rows_per_check,
              "data":data,"shards":[m for m,_ in shards],"theorem":final}
    (output/"modules.json").write_text(json.dumps(manifest,indent=2)+"\n")
    return manifest


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--rows-per-module",type=int,default=32)
    p.add_argument("--rows-per-check",type=int,default=4)
    a=p.parse_args()
    m=generate(a.source,a.output,a.rows_per_module,a.rows_per_check)
    print(m["case"],m["rows"],len(m["shards"]),m["source_sha256"])
