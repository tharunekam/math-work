from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0,str(HERE.parent/"search"))
from high_side import certify


def certificate(t):
    tag,*args=t
    if tag=="c":
        a,d=args
        return f".conflict {a} {d}"
    if tag=="p":
        rows,=args
        return ".packing ["+", ".join(f"({a},{d})" for a,d in rows)+"]"
    x,on,off=args
    assert tag=="s"
    return f".split {x} ({certificate(on)}) ({certificate(off)})"


def lean_list(values):
    return "["+", ".join(map(str,values))+"]"


def generate():
    fixed,target=5999941,689079
    yes=[2*i for i in range(23) if fixed>>i&1]
    no=[2*i for i in range(23) if not (fixed>>i&1)]
    base_yes,base_no=yes[:],no[:]
    selected=excluded=0
    remaining=set(range(22))
    records,imports,steps=[],[],[]
    while remaining:
        candidates=[]
        for j in remaining:
            bit=1<<j
            want=bool(target&bit)
            t,r=certify(fixed,0,22,selected|(0 if want else bit),excluded|(bit if want else 0))
            candidates.append((r["nodes"],r.get("progressions",0),j,t))
        nodes,rows,j,t=min(candidates)
        remaining.remove(j)
        want=bool(target>>j&1)
        x=2*j+1
        bad_yes=yes if want else [x]+yes
        bad_no=[x]+no if want else no
        i=len(records)
        mod=f"Unique45Step{i:02}"
        text=f"""import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject{x} : Certificate :=
  {certificate(t)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked{x} : check 45 22 reject{x}
    {lean_list(bad_yes)} {lean_list(bad_no)} = true := by decide +kernel

end Erdos142Interval90.UniquePacking
"""
        (HERE/(mod+".lean")).write_text(text)
        imports.append("import "+mod)
        steps.append(f"  have h{i+1} := force_{'on' if want else 'off'} (x := {x}) free large h{i} (by decide) reject{x} checked{x}")
        records.append({"step":i,"odd_index":j,"original":x,"value":want,"nodes":nodes,"rows":rows,
                        "module":mod,"sha256":sha256(text.encode()).hexdigest()})
        if want:
            selected|=1<<j
            yes=[x]+yes
        else:
            excluded|=1<<j
            no=[x]+no
    assert selected==target and selected|excluded==(1<<22)-1
    final="""import Unique45Composition
"""+'\n'.join(imports)+"""

namespace Erdos142Interval90.UniquePacking

open FourTermInterval FourTermInterval.Extrema FourTermInterval.Packing

private theorem end_checked : checkTrail 45 22 22 1 689079 .done
    """+lean_list(yes)+" "+lean_list(no)+""" = true := by decide +kernel

theorem unique_45_case {s : Nat → Bool} (free : Free s 45)
    (fixed : mask (fun j => s (2*j)) 0 23 = 5999941)
    (size : count (fun j => s (2*j+1)) 0 22 = 11) :
    mask (fun j => s (2*j+1)) 0 22 = 689079 := by
  have ev := (same_totals (f := fun j => s (2*j)) (g := (5999941 : Nat).testBit)
    0 23 (fun j _ hj => even_bit fixed (by omega))).1
  have twelve : count (5999941 : Nat).testBit 0 23 = 12 := by decide +kernel
  have large : 22 < count s 0 45 := by rw [count_45, ev, twelve, size]; decide
  have h0 : Known s 45 """+lean_list(base_yes)+" "+lean_list(base_no)+""" := by
    exact ⟨fun x hx => (even_facts fixed true x hx).2, fun x hx => even_facts fixed false x hx⟩
"""+'\n'.join(steps)+"""
  have agree := trail_sound free large .done _ _ h22.on h22.off end_checked
  have odd := (same_totals (f := fun j => s (2*j+1)) (g := (689079 : Nat).testBit)
    0 22 (fun j _ hj => agree j (by omega))).2
  exact odd.trans (by decide +kernel)

#print axioms unique_45_case

end Erdos142Interval90.UniquePacking
"""
    (HERE/"Unique45.lean").write_text(final)
    return {"fixed":fixed,"target":target,"nodes":sum(r["nodes"] for r in records),
            "progressions":sum(r["rows"] for r in records),"steps":records,
            "source_sha256":sha256(final.encode()).hexdigest()}


if __name__=="__main__":
    print(json.dumps(generate(),indent=2))
