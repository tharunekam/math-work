"""Emit the rounded six-site seed cover and its actual labelled seven-site images.

Input truth about a chart is restricted to the checked six-site classifier.
Every absent terning row is excluded by an explicit six-subset: the complete
seven-site arithmetic in this stage requires no circle-line pruning.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from emit_complete_six_orbits import words
from emit_ordinary_seed_proofs import CAT, NAMESPACE, array, ls, module, normalized, write

PIN = "83870175b5dc995710ad410b9df2c9a951116ee836a35afdf4fe66d25e9727c3"
E6 = list(itertools.combinations(range(6), 2))
E7 = list(itertools.combinations(range(7), 2))
LAYOUTS = list(itertools.combinations(range(7), 6))
PACKED = [sum(v*8**i for i,v in enumerate(p)) for p in LAYOUTS]
PERMS = list(itertools.permutations(range(7)))
SLICES = [[E7.index((p[a],p[b])) for a,b in E6] for p in LAYOUTS]


def tag(source, rare):
    ordinary = {}
    return [3 if c==rare else ordinary.setdefault(c,len(ordinary)) for c in source]


def classify(allowed, base):
    selectors, positive, children = [], [], {}
    for row in range(729):
        full = [row // 3**i % 3 if j==6 else base[E6.index((i,j))] for i,j in E7]
        missing = next((i for i,sub in enumerate(SLICES)
                        if normalized(full[pos] for pos in sub) not in allowed), None)
        if missing is None:
            selectors.append(0)
            positive.append(row)
            children[row] = full
        else:
            selectors.append(PACKED[missing])
    return selectors, positive, children


def positive_chart(full, word):
    target = list(map(int,word))
    for perm in PERMS:
        ordinary, used = {3:3}, {3}
        for (i,j), c in zip(E7,target):
            src=full[E7.index(tuple(sorted((perm[i],perm[j]))))]
            if src in ordinary:
                if ordinary[src]!=c:
                    break
            elif c in used:
                break
            else:
                ordinary[src]=c
                used.add(c)
        else:
            remaining=iter(sorted(set(range(4))-used))
            for u in range(4):
                if u not in ordinary:
                    ordinary[u]=next(remaining)
            p=sum(i*8**k for k,i in enumerate(perm))
            h=sum(ordinary[c]*4**c for c in range(4))
            return p,h
    raise ValueError("Unrealized seven-site chart")


def emit(out,rid,rare,base,allowed,expected):
    label=f"Exceptional{rid}Hue{rare}"
    selectors, positive, children=classify(allowed,base)
    assert positive==sorted(expected)
    root=sum(c*4**i for i,c in enumerate(base))
    dname=label+"Data"
    case=label+"Case"
    parts=[]
    lines=module(["OrdinarySeedCore","ExceptionalHeptadTransport"])
    for page,off in enumerate(range(0,729,64)):
        name=label+"Rows"+str(page)
        parts.append(name)
        lines.append("@[expose] def "+name+" : Array Nat := "+array(selectors[off:off+64]))
    lines += ["@[expose] def "+case+" : Evidence := {",f"  order := 6, root := {root},",
              "  layouts := "+ls(PACKED)+", positive := "+ls(positive)+",",
              "  selectors := "+array(parts)+" }",
              "theorem "+case+"_layouts : legal "+case+"=true := by decide +kernel"]
    witnesses=[]
    for row,word in expected.items():
        p,h=positive_chart(children[row],word)
        integer=sum(int(c)*4**j for j,c in enumerate(word))
        theorem=label+"Display"+str(row)
        lines += [f"theorem {theorem} : Heptad.aligned {root} {row} {integer} {p} {h}=true := by decide +kernel"]
        witnesses.append({"row":row,"word":word,"chart":p,"palette":h,"theorem":theorem})
    lines+=["end "+NAMESPACE]
    lines+=["#print axioms "+NAMESPACE+"."+r["theorem"] for r in witnesses]
    write(out/(dname+".lean"),lines)
    pages=[]
    for page,off in enumerate(range(0,729,64)):
        width=min(64,729-off)
        name=label+"Page"+str(page)
        th=label+"CheckedPage"+str(page)
        write(out/(name+".lean"),module([dname])+[
          f"theorem {th} : ∀ j : Fin {width}, check {case} ({off}+j.val)=true := by decide +kernel",
          "end "+NAMESPACE,"#print axioms "+NAMESPACE+"."+th])
        pages.append({"module":name,"theorem":th,"start":off,"width":width})
    name=label+"Checked"
    lines=module([r["module"] for r in pages])
    lines += [f"theorem {label}_checked (r : Fin 729) : check {case} r.val=true := by",
              "  have limit := r.isLt"]
    for k,page in enumerate(pages):
        last=k+1==len(pages)
        low,w=page["start"],page["width"]
        if not last:
            lines.append(f"  by_cases cut{k} : r.val < {low+w}")
        indent="  " if last else "    "
        lines += [("  " if last else "  · ")+f"have lower : {low}≤r.val := by omega",
                  indent+f"let j : Fin {w} := ⟨r.val-{low},by omega⟩",
                  indent+f"have eq : {low}+j.val=r.val := by dsimp [j]; omega",
                  indent+"simpa only [eq] using "+page["theorem"]+" j"]
    lines += [f"theorem {label}_physical (r : Fin 729)",
              "    (h : ∀ c, (chartVertices c).Nodup → (∀ v∈chartVertices c, v≤6) →",
              f"       AllSix.recognizes (selectedWord {case}.order {case}.root r.val c)=true) :",
              "    r.val ∈ ("+ls(positive)+" : List Nat) := by",
              f"  exact permitted_of_check {case} r.val ({label}_checked r) (fun c hc =>",
              f"    h c (required_layout {case} {case}_layouts c hc).1 (required_layout {case} {case}_layouts c hc).2)",
              "end "+NAMESPACE,"#print axioms "+NAMESPACE+"."+label+"_physical"]
    write(out/(name+".lean"),lines)
    return {"id":rid,"rare":rare,"data":dname,"pages":pages,"aggregate":name,
            "positive":positive,"display":witnesses,"rows":729}


def main():
    catalogue, transcript, out = map(Path,sys.argv[1:])
    raw=catalogue.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==CAT
    rows={}
    for line in raw.decode().splitlines():
        rid,flag,n,word=line.split()
        if flag=="K" and n=="6": rows[int(rid)]=tuple(map(int,word))
    assert len(rows)==111
    allowed=words(sorted(rows.items()))
    assert len(allowed)==47306
    data=transcript.read_bytes()
    assert hashlib.sha256(data).hexdigest()==PIN
    out.mkdir(parents=True,exist_ok=True)
    manifest=[]
    for q in json.loads(data)["bases"].values():
        for rid,rare in q["roots"]:
            expected={row:word for r,h,row,word in q["accepted"] if (r,h)==(rid,rare)}
            manifest.append(emit(out,rid,rare,tag(rows[rid],rare),allowed,expected))
    assert len(manifest)==64 and sum(len(r["positive"]) for r in manifest)==45
    assert len({w["word"] for r in manifest for w in r["display"]})==24
    (out/"exceptional-seeds.json").write_text(json.dumps(manifest,indent=2)+"\n")


if __name__=="__main__":
    main()
