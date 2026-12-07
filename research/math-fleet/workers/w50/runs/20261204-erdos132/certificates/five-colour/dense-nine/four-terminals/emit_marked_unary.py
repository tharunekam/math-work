"""Emit the 194 finite unary domains, each screened only on six-site faces."""
from __future__ import annotations
import hashlib
import itertools
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from emit_complete_six_orbits import words
from emit_ordinary_seed_proofs import CAT, array, ls, normalized, write

NAMESPACE="Erdos132.DenseProjection.MarkedSpoke"
PIN="718c0e951f27fcd6368136b752df77e7592bfd451f6f70cc11ff2b8bf0889094"
FACES=list(itertools.combinations(range(8),6))
SLOTS8=list(itertools.combinations(range(8),2))
SLOTS7=list(itertools.combinations(range(7),2))
SLICE=[[SLOTS8.index((a,b)) for a,b in itertools.combinations(face,2)] for face in FACES]
PACKED=[sum(v*8**i for i,v in enumerate(face)) for face in FACES]


def header(deps):
    return ["module","prelude",*["public import "+d for d in deps],"public section",
            "namespace "+NAMESPACE,"set_option maxHeartbeats 0","set_option maxRecDepth 100000"]


def scan(key,mask,allowed):
    root=list(map(int,key))
    code=list(map(int,mask))
    n=3**code.count(9)
    valid,selectors=[],[]
    for row in range(n):
        k=iter(row//3**i%3 for i in range(code.count(9)))
        spoke=[next(k) if c==9 else c for c in code]
        full=[spoke[i] if j==7 else root[SLOTS7.index((i,j))] for i,j in SLOTS8]
        for c,slots in enumerate(SLICE):
            w=[full[s] for s in slots]
            if len(set(w))<=4 and normalized(w) not in allowed:
                selectors.append(PACKED[c])
                break
        else:
            valid.append(row); selectors.append(0)
    return valid,selectors,n


def emit(out,identifier,key,mask,valid,selectors,total):
    tag="MarkedUnary"+str(identifier)
    case=tag+"Case"
    data=tag+"Data"
    root=sum(int(c)*4**i for i,c in enumerate(key))
    m=sum((5 if int(c)==9 else int(c))*8**i for i,c in enumerate(mask))
    names,lines=[],header(["MarkedSpokeCore"])
    for j,offset in enumerate(range(0,total,64)):
        name=tag+"Selectors"+str(j)
        names.append(name)
        lines.append(f"@[expose] def {name} : Array Nat := "+array(selectors[offset:offset+64]))
    lines += [f"@[expose] def {case} : Evidence := {{ root := {root}, mask := {m},",
              "  layouts := "+ls(PACKED)+", positive := "+ls(valid)+",",
              "  selectors := "+array(names)+" }",
              f"theorem {case}_legal : legal {case}=true := by decide +kernel",
              "end "+NAMESPACE]
    write(out/(data+".lean"),lines)
    pages=[]
    for j,offset in enumerate(range(0,total,64)):
        width=min(64,total-offset)
        name=tag+"Page"+str(j)
        th=tag+"CheckedPage"+str(j)
        write(out/(name+".lean"),header([data])+[
            f"theorem {th} : ∀ x : Fin {width}, check {case} ({offset}+x.val)=true := by decide +kernel",
            "end "+NAMESPACE,"#print axioms "+NAMESPACE+"."+th])
        pages.append(dict(module=name,theorem=th,start=offset,width=width))
    final=tag+"Checked"
    lines=header([p["module"] for p in pages])
    lines.extend([f"theorem {tag}_checked (r : Fin {total}) : check {case} r.val=true := by",
                  "  have limit := r.isLt"])
    for i,page in enumerate(pages):
        off,w=page["start"],page["width"]
        last=i+1==len(pages)
        if not last: lines.append(f"  by_cases cut{i} : r.val < {off+w}")
        b="  " if last else "    "
        lines += [("  " if last else "  · ")+f"have low : {off}≤r.val := by omega",
                  b+f"let j : Fin {w} := ⟨r.val-{off},by omega⟩",
                  b+f"have eq : {off}+j.val=r.val := by dsimp [j]; omega",
                  b+"simpa only [eq] using "+page["theorem"]+" j"]
    lines += [f"theorem {tag}_physical (r : Fin {total})",
              "    (h : ∀ c, (OrdinarySeed.chartVertices c).Nodup →",
              "      (∀ v∈OrdinarySeed.chartVertices c, v<8) →",
              f"      (face {root} {m} r.val c).eraseDups.length≤4 →",
              f"      AllSix.recognizes (encoded (face {root} {m} r.val c))=true) :",
              "    r.val∈("+ls(valid)+" : List Nat) := by",
              f"  exact permitted {case} r.val {case}_legal ({tag}_checked r) h",
              "end "+NAMESPACE,"#print axioms "+NAMESPACE+"."+tag+"_physical"]
    write(out/(final+".lean"),lines)
    return dict(number=identifier,key=key,mask=mask,root=root,spoke_mask=m,rows=total,
                positive=valid,data=data,pages=pages,aggregate=final)


def main():
    source,transcript,out=map(Path,sys.argv[1:])
    text=source.read_bytes()
    assert hashlib.sha256(text).hexdigest()==CAT
    six=[]
    for l in text.decode().splitlines():
        i,t,n,w=l.split()
        if t=="K" and n=="6":six.append((int(i),tuple(map(int,w))))
    assert len(six)==111
    allowed=words(six)
    assert len(allowed)==47306
    raw=transcript.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==PIN
    roles=json.loads(raw)["roles"]
    out.mkdir(parents=True,exist_ok=True)
    manifest=[]
    for i,(descriptor,expected) in enumerate(roles):
        key,mask=descriptor.split("/")
        valid,selectors,total=scan(key,mask,allowed)
        assert valid==expected
        manifest.append(emit(out,i,key,mask,valid,selectors,total))
    assert len(manifest)==194 and sum(x["rows"] for x in manifest)==80190
    assert sum(len(x["positive"]) for x in manifest)==145
    (out/"marked-unary.json").write_text(json.dumps(manifest,indent=2)+"\n")


if __name__=="__main__":
    main()
