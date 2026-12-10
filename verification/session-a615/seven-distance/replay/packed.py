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


def document(group):
    out=["import TwinScript","import TwinStarts","","namespace Cage70.TwinSearch",
         "set_option maxHeartbeats 0","set_option maxRecDepth 100000",""]
    for i,depth,cert in group:
        out.extend([f"theorem start{i} : closed ((starts[{i}]?).getD (0,0)) :=",
            f"  accept_sound (d := {depth}) (n := {hex(cert)}) (by decide +kernel)",
            f"#print axioms start{i}",""])
    out.extend(["end Cage70.TwinSearch",""])
    return "\n".join(out)


def assemble(names,total):
    intro="".join("import "+name+"\n" for name in names)
    pre=""" 
namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

theorem prepend {u : ℕ × ℕ} {us : List (ℕ × ℕ)} (h : closed u)
    (rest : ∀ p ∈ us, closed p) : ∀ p ∈ u::us, closed p := by
  intro p mem
  rcases List.mem_cons.mp mem with eq | tail
  · exact eq.symm ▸ h
  · exact rest p tail

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exhaustive : ∀ p ∈ starts, closed p :=
  """
    final="""

theorem replay {R : Inc} (h : ValidInc 35 R) {g : Table} (sym : SymmI g)
    (sub : Admissible g (fun s x y => side R s x y = true))
    (member : (g.pt,g.ln) ∈ starts)
    (noClique : ∀ s, ¬ ∃ S : Finset V, S.card = 5 ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant (side R s) i j) : False :=
  exhaustive _ member R ⟨h,noClique,sub,sym,empty_ok _⟩

end Cage70.TwinSearch
#print axioms Cage70.TwinSearch.exhaustive
#print axioms Cage70.TwinSearch.replay
"""
    proof="".join(f"prepend start{i} ("+("\n  " if i%4==3 else "") for i in range(total))
    return intro+pre+proof+"show ∀ p ∈ ([] : List (ℕ × ℕ)), closed p from by simp"+")"*total+final


def build(source,work,results):
    tables=generate(source.read_text())
    assert lean(tables).encode()==(work/"TwinStarts.lean").read_bytes()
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
    modules=[]
    for j,group in enumerate(groups):
        name=f"TwinBlock{j}"
        Path(name+".lean").write_text(document(group))
        print(name,group[0][0],group[-1][0],len(document(group)),flush=True)
        modules.append(name)
    Path("TwinReplay.lean").write_text(assemble(modules,len(tables)))
    return modules
