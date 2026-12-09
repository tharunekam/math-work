"""Split the exact generated theorem into separately kernel-checked interval modules."""
from pathlib import Path
import hashlib
import json
import re
import sys

def glue(segments, cutoff):
    proof = []
    level = 0
    while len(segments) > 1:
        merged = []
        for i in range(0, len(segments), 2):
            first, start, width = segments[i]
            if i+1 == len(segments):
                merged.append(segments[i])
                continue
            right, split, extra = segments[i+1]
            assert start+width == split
            name = f"combined{level}_{start}"
            proof.extend([f"private theorem {name} : ∀ i, {start} ≤ i → i < {start+width+extra} → HasSmallDivisor anchor {cutoff} i :=",
                          f"  join (start := {start}) (m := {width}) (n := {extra}) {first} {right}", ""])
            merged.append((name,start,width+extra))
        segments = merged
        level += 1
    return "\n".join(proof), segments[0]

def emit(source, directory, parallel_width):
    raw = Path(source).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="d0b97eb549890f713c02d5ec1d8f48f510eee603cf0065859edb0f11c46f6d38"
    program=raw.decode()
    directory=Path(directory)
    directory.mkdir(parents=True,exist_ok=True)
    common="open W388CoverCertificate W388BitCover\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n"
    namespace="W388BitNumerical1000566"
    anchor=re.search(r"^def anchor : Nat := 0x[0-9a-f]+$",program,re.M).group()
    files={"Bit1000566Anchor.lean":f"prelude\nimport BitCover\n\nnamespace {namespace}\n{anchor}\nend {namespace}\n"}
    chunks=re.findall(r"(private def rows([0-9]+) : Rows :=\n[^\n]+\n\nprivate theorem segment[0-9]+ : ∀ i, ([0-9]+) ≤ i → i < ([0-9]+) → HasSmallDivisor anchor 130087 i :=\n[^\n]+\n)",program)
    assert len(chunks)==245
    for i,(_,offset,start,end) in enumerate(chunks):
        assert int(offset)==4096*i and int(start)==int(offset)+1 and int(end)-int(start)==min(4096,1000565-int(offset))
    roots=[]
    order=["Bit1000566Anchor"]
    for n,at in enumerate(range(0,len(chunks),parallel_width)):
        module=f"Bit1000566Slice{n:03d}"
        rows=chunks[at:at+parallel_width];segments=[("segment"+o,int(start),int(end)-int(start)) for _,o,start,end in rows]
        join,(last,lo,sp)=glue(segments,130087)
        name="block"+str(n)
        tmp=f"prelude\nimport Bit1000566Anchor\n\nnamespace {namespace}.{module}\n{common}\n"
        tmp+="\n".join(row[0] for row in rows)+"\n"+join+"\n"
        tmp+=f"theorem {name} : ∀ i, {lo} ≤ i → i < {lo+sp} → HasSmallDivisor anchor 130087 i := {last}\n"
        tmp+=f"#print axioms {name}\n\nend {namespace}.{module}\n"
        files[module+".lean"]=tmp;order.append(module);roots.append((module+"."+name,lo,sp))
    join,(last,lo,sp)=glue(roots,130087)
    assert (lo,sp)==(1,1000565)
    final="prelude\n"+"\n".join("import "+m for m in order[1:])+f"\n\nnamespace {namespace}\n{common}\n"+join+"\n"
    final+=f"theorem small_divisors : ∀ n, 1 ≤ n → n ≤ 1000565 → HasSmallDivisor anchor 130087 n := by\n  intro n lo hi\n  exact {last} n lo (by omega)\n"
    final+=f"\n#print axioms small_divisors\n\nend {namespace}\n"
    files["BitNumerical1000566.lean"]=final;order.append("BitNumerical1000566")
    for name,text in files.items():(directory/name).write_bytes(text.encode())
    manifest=dict(original_sha256=hashlib.sha256(raw).hexdigest(),max_windows_per_module=parallel_width,intervals=245,
      order=order,sources={n:hashlib.sha256(t.encode()).hexdigest() for n,t in files.items()})
    (directory/"slices.json").write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf8")
    return manifest

if __name__=="__main__":
    print(json.dumps(emit(sys.argv[1],sys.argv[2],int(sys.argv[3])),indent=2))
