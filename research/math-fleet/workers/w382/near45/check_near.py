"""Use the accepted 45-site classification to prove five successive exact ranks."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"census"))
from native_project import configure


def balanced(parts, join):
    if len(parts)==1:
        return parts[0]
    i=len(parts)//2
    return join(balanced(parts[:i],join),balanced(parts[i:],join))


def run(build,prior,exe):
    stock,version,restore=configure(build,prior,exe)
    assert (build/"canonical44-closure.json").is_file()
    folders=[HERE]+[ROOT/d for d in ("boundary","census","lean","forest","unit","extrema","affine","joins","halves")]
    compiled=set()
    archived=json.loads((build/"canonical44-closure.json").read_bytes())
    def ensure(name):
        if name=="Std" or name in compiled:
            return
        if name in archived:
            assert hashlib.sha256((build/(name+".lean")).read_bytes()).hexdigest()==archived[name]
            assert (build/(name+".olean")).stat().st_size>0
            return
        if name in stock.BASE:
            restore(name)
        else:
            src=next(d/(name+".lean") for d in folders if (d/(name+".lean")).is_file())
            shutil.copyfile(src,build/(name+".lean"))
            for child in stock.imports(src):
                ensure(child)
            stock.kernel(build,name)
        compiled.add(name)
    ensure("Near45Core")
    full=json.loads((ROOT/"sharp68/extreme-45-fringes.json").read_bytes())
    words=[r["word"] for r in full["23"]["cases"]]
    extreme=[r["word"] for r in full["24"]["cases"]]
    assert len(words)==2892 and hashlib.sha256(("\n".join(map(str,words))+"\n").encode()).hexdigest()=="78f1cfb7953301e3667618667eb33e0af6221daaa8cdcd004743e09820026bfe"
    assert extreme==[31804531573431,32608170874599]
    targets=json.loads((HERE/"ranks.json").read_bytes())
    def kernel(name,deps,lines):
        text=["import "+d for d in deps]+["","namespace Erdos142Interval90.Near45",
            "open FourTermInterval Erdos142Interval90.PackedWindow","set_option maxHeartbeats 0",
            "set_option maxRecDepth 131072",""]+lines+["","end Erdos142Interval90.Near45",""]
        (build/(name+".lean")).write_text("\n".join(text),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    def page(first):
        n=first//64
        label=f"physical{n}"
        lines=[f"def {label} : List Nat := "+str(words[first:first+64])]
        for t in targets:
            m=t["fringe"];b=t["population23_fringe"]
            for w in words[first:first+64]:
                for u in range(1<<m):
                    if u.bit_count()<=b:
                        continue
                    fullword=u+(w<<m)
                    assert any(fullword & (fullword>>d) & (fullword>>(2*d)) & (fullword>>(3*d))
                               for d in range(1,(m+44)//3+1))
            lines+=[f"theorem {label}L{m} : {label}.all (capped {m} {b}) = true := by decide +kernel"]
        return label,kernel(f"Near45Page{n}",["Near45Core"],lines)
    with ThreadPoolExecutor(max_workers=2) as pool:
        pieces=list(pool.map(page,range(0,len(words),64)))
    labels,deps=map(list,zip(*pieces))
    lines=["def bank : List Nat := "+balanced(labels,lambda a,b:f"({a} ++ {b})"),
           "theorem sameBank : bank = CatalogueOrder.sorted := by decide +kernel"]
    exports=[]
    for t in targets:
        n,m=t["width"],t["fringe"]
        lo,a,b,maximum,w=t["low_bound"],t["population23_fringe"],t["population24_fringe"],t["maximum"],t["witness"]
        lines += [f"theorem all{m} : CatalogueOrder.sorted.all (capped {m} {a}) = true := by",
                  "  rw [←sameBank]","  unfold bank",
                  "  simp only [List.all_append, "+", ".join(l+f"L{m}" for l in labels)+", Bool.and_self]",
                  f"theorem upper{n} {{s : Nat → Bool}} (free : Free s {n}) : count s 0 {n} ≤ {maximum} := by",
                  f"  exact upper (m := {m}) (low := {lo}) (high := {a}) (high24 := {b}) (target := {maximum}) free",
                  f"    (by decide +kernel) all{m} (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)",
                  f"theorem attained{n} : ∃ s : Nat → Bool, Free s {n} ∧ count s 0 {n} = {maximum} :=",
                  f"  ⟨Nat.testBit {w}, PackedFree.sound {n} {w} (by decide +kernel), by decide +kernel⟩",
                  f"theorem exact{n} : (∀ s : Nat → Bool, Free s {n} → count s 0 {n} ≤ {maximum}) ∧",
                  f"    ∃ s : Nat → Bool, Free s {n} ∧ count s 0 {n} = {maximum} := ⟨fun _ free => upper{n} free, attained{n}⟩"]
        exports.extend([f"upper{n}",f"attained{n}",f"exact{n}"])
    result=kernel("Near45Complete",deps,lines)
    ax=stock.audit(build,"Near45Audit",[(result,"Erdos142Interval90.Near45."+n) for n in exports])
    receipt=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
                 results=targets,axioms=ax,exit_status=0,archived_modules=len(archived))
    (build/"near45.receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]))
