"""Pack the independently checked split trees and make the Lean declarations.

Session sess-20261210-0059-a615. No proof trusts the certificate generator.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
from starts import generate,lean


def node(lines):
    kind,x,*rest=map(int,next(lines).split())
    children=[]
    if kind==3:
        assert x in range(2) and len(rest)==1 and rest[0].bit_count()==5
        return (kind,x,rest[0])
    assert x in range(70) and kind in range(3)
    count,*actions=rest
    hints=actions[:count]
    opts=actions[count:]
    assert all(0<=h<2450 for h in hints)
    assert (kind==0 and not opts) or (kind==1 and len(opts)==1) or (kind==2 and opts)
    if kind==0:
        tree=(kind,x)
    elif kind==1:
        tree=(kind,x*35+opts[0]//35,node(lines))
    else:
        tree=(kind,x,tuple((a//35,a%35,node(lines)) for a in opts))
    for h in reversed(hints):
        tree=(4,h,tree)
    return tree


def pack(t):
    kind,x,*rest=t
    if kind==0:
        return x*4,1
    if kind==3:
        return (rest[0]*2+x)*4,1
    if kind in (1,4):
        child,d=pack(rest[0])
        return (2 if kind==1 else 1)+(x<<2)+(child<<14),d+1
    assert kind==2
    tail=0
    height=1
    for y,z,branch in reversed(rest[0]):
        assert y in range(35) and z in range(35)
        child,level=pack(branch)
        pair=y!=z
        k=(35*y+z if pair else y)+1
        offset=13 if pair else 8
        payload=child
        if tail:
            width=child.bit_length()
            assert width<131072
            payload=width+(child<<17)+(tail<<(17+width))
        tail=int(pair)+2*int(tail!=0)+(k<<2)+(payload<<offset)
        height=1+max(height,level)
    return 3+(x<<2)+(tail<<9),height+1


def decode(d,n):
    assert d>0
    v=n>>2
    tag=n%4
    if tag==0:
        return (0,v) if v<70 else (3,v%2,v>>1)
    if tag in (1,2):
        return (4 if tag==1 else 1,v%4096,decode(d-1,n>>14))
    children=[]
    t=n>>9
    while t:
        d-=1
        assert d>0
        pair=t%2
        k=(t>>2)%(2048 if pair else 64)-1
        y=k//35 if pair else k
        z=k%35
        tail=t>>(13 if pair else 8)
        if t&2:
            width=tail%131072
            child=(tail>>17)%(1<<width)
            t=tail>>(17+width)
        else:
            child=tail
            t=0
        children.append((y,z,decode(d-1,child)))
    return (2,v%128,tuple(children))


def compact(groups):
    lines=["import TwinScript\nimport TwinsBuild\n\nnamespace Cage70.TwinSearch\nopen Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip\nopen Cage70.Strip.Search Finset\n\ndef starts : List (ℕ × ℕ) := (List.finRange 174).map Cage70.Twins.packedSeed\n\ndef safe (l : List (ℕ × ℕ)) := ∀ p ∈ l, closed p\n\ndef verify : List ℕ → List (ℕ × ℕ) → Bool\n  | [], _ => true\n  | n::ns, p::ps => accepts p 64 n && verify ns ps\n  | _, [] => false\n\ntheorem attach {ns : List ℕ} {l : List (ℕ × ℕ)} (h : verify ns l = true)\n    (r : safe (l.drop ns.length)) : safe l := by\n  induction ns generalizing l with\n  | nil => exact r\n  | cons n ns ih =>\n    cases l with\n    | nil => simp [verify] at h\n    | cons u us =>\n      rw [verify,Bool.and_eq_true] at h\n      have ok := ih h.2 r\n      intro v mem\n      rcases List.mem_cons.mp mem with e|tail\n      · subst v\n        exact accept_sound h.1\n      · exact ok v tail\n\ntheorem noneLeft : safe [] := by simp [safe]\n"]
    tail="noneLeft"
    for g in reversed(groups):
        i=g[0][0]
        key="exhaustive" if i==0 else "suffix"+str(i)
        ty="starts" if i==0 else f"(starts.drop {i})"
        assert all(d<=64 for _,d,n in g)
        codes=",\n    ".join(hex(n) for _,d,n in g)
        lines += ["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                  f"theorem {key} : safe {ty} :=",
                  f"  attach (ns := [{codes}]) (by decide +kernel) {tail}",""]
        tail=key
    lines.append("\ntheorem replay {R : Inc} (h : ValidInc 35 R) {g : Table} (sym : SymmI g)\n    (sub : Admissible g (fun s x y => side R s x y = true))\n    (member : (g.pt,g.ln) ∈ starts)\n    (noClique : ∀ s, ¬ ∃ S : Finset V, S.card = 5 ∧\n      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant (side R s) i j) : False :=\n  exhaustive _ member R ⟨h,noClique,sub,sym,empty_ok _⟩\n\nend Cage70.TwinSearch\n#print axioms Cage70.TwinSearch.exhaustive\n#print axioms Cage70.TwinSearch.replay\n")
    return "\n".join(lines)

def build(source,work,results):
    tables=generate(source.read_text())
    assert lean(tables).encode()==(work.parent/"replay/TwinStarts.lean").read_bytes()
    stdin=str(len(tables))+"\n"+"\n".join(" ".join(
        f"{(a>>(35*x))%(2**35):x}" for a in row for x in range(35)) for row in tables)
    subprocess.run(["g++","-O3","-std=c++17",str(work/"trace.cpp"),"-o","twin"],check=True)
    raw=subprocess.run(["./twin"],input=stdin,text=True,capture_output=True,check=True)
    print(raw.stderr,flush=True)
    (results/"twins.txt").write_text(raw.stdout)
    segments=raw.stdout.split("case ")[1:]
    assert len(segments)==len(tables)
    groups=[]
    group=[]
    weight=0
    index=[]
    for i,segment in enumerate(segments):
        data=iter(segment.splitlines())
        assert int(next(data))==i
        tree=node(data)
        assert next(data,None) is None
        n,d=pack(tree)
        assert decode(d,n)==tree
        bits=n.bit_length()
        index.append({"i":i,"states":segment.count("\n")-1,"bits":bits,"height":d,
                      "sha256":hashlib.sha256(segment.encode()).hexdigest()})
        if group and weight+bits>42000:
            groups.append(group)
            group=[]
            weight=0
        weight+=bits
        group.append((i,d,n))
    if group:
        groups.append(group)
    (results/"index.json").write_text(json.dumps(index,indent=2)+"\n")
    output=compact(groups)
    Path("TwinReplay.lean").write_text(output)
    print("bytes",len(output.encode()),"groups",len(groups),"states",sum(e["states"] for e in index),
          "bits",sum(e["bits"] for e in index),"sha256",hashlib.sha256(output.encode()).hexdigest())
    return "TwinReplay"
