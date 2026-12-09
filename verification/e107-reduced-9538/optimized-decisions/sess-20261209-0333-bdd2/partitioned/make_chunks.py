"""Replace every_case's single universal decision with independently kernel-checked ranges."""
from pathlib import Path
import argparse
import hashlib
import json

def dispatch(width):
    total = 990
    if not 1 <= width <= total:
        raise ValueError("width must lie between 1 and 990")
    lines = ["""private abbrev E107Window (P : Nat → Prop) (s n : Nat) : Prop :=
  ∀ j : Fin n, P (s + j.val)

private theorem e107WindowJoin {P : Nat → Prop} {s n m : Nat}
    (left : E107Window P s n) (right : E107Window P (s+n) m) :
    E107Window P s (n+m) := by
  intro j
  have hj := j.isLt
  by_cases bound : j.val < n
  · exact left ⟨j.val, bound⟩
  · let k : Fin m := ⟨j.val - n, by omega⟩
    have atRight := right k
    have indexEq : s + n + k.val = s + j.val := by dsimp [k]; omega
    simpa only [indexEq] using atRight

private def e107DispatchCase (n : Nat) : Prop :=
  complete ⟨n % 990, Nat.mod_lt _ (by decide)⟩

private instance (n : Nat) : Decidable (e107DispatchCase n) :=
  inferInstanceAs (Decidable (complete ⟨n % 990, Nat.mod_lt _ (by decide)⟩))
"""]
    nodes = []
    for i in range(0,total,width):
        n = min(width,total-i)
        name = f"e107Window_{i}_{i+n}"
        nodes.append((i,n,name))
        lines.append(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\nprivate theorem {name} : E107Window e107DispatchCase {i} {n} := by decide +kernel\n")
    while len(nodes) > 1:
        next_level = []
        for a in range(0,len(nodes),2):
            pos,n,left=nodes[a]
            if a+1==len(nodes):
                next_level.append(nodes[a])
                continue
            p,m,right=nodes[a+1]
            assert pos+n==p
            nsum=n+m;name=f"e107Window_{pos}_{pos+nsum}"
            lines.append(f"private theorem {name} : E107Window e107DispatchCase {pos} {nsum} :=\n  e107WindowJoin (s := {pos}) (n := {n}) (m := {m}) {left} {right}\n")
            next_level.append((pos,nsum,name))
        nodes=next_level
    lines.append(f"""private theorem every_case : ∀ i : Fin 990, complete i := by
  intro i
  have h := {nodes[0][2]} i
  change complete ⟨(0+i.val)%990, _⟩ at h
  simpa only [Nat.zero_add, Nat.mod_eq_of_lt i.isLt] using h
""")
    return "\n".join(lines)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("input",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--receipt",type=Path);p.add_argument("--width",type=int,default=32);p.add_argument("--probe",action="store_true")
    args=p.parse_args();original=args.input.read_bytes();old=original.decode("utf-8")
    needle="set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\nprivate theorem every_case : ∀ i : Fin 990, complete i := by decide +kernel"
    assert old.count(needle)==1
    block=dispatch(args.width)
    if args.probe:
        stem="import Init\nprivate def complete (i : Fin 990) : Prop := i.val < 990\nprivate instance (i : Fin 990) : Decidable (complete i) := inferInstanceAs (Decidable (i.val < 990))\n"
        candidate=stem+block+"\n#print axioms every_case\n"
    else:
        candidate=old.replace(needle,block)
    content=candidate.encode();assert len(content)<=524288, f"{len(content)} bytes exceeds upstream limit"
    before, after = old.split(needle)
    digest = lambda data: hashlib.sha256(data).hexdigest()
    proof = {
        "input_sha256": digest(original), "output_sha256": digest(content),
        "input_bytes": len(original), "output_bytes": len(content), "official_file_cap": 524288,
        "width": args.width, "windows": (990+args.width-1)//args.width,
        "dispatcher_bytes": len(block.encode()), "standalone_index_probe": args.probe,
    }
    if not args.probe:
        assert before.encode()+block.encode()+after.encode()==content
        assert content.count(block.encode())==1
        assert content.replace(block.encode(),needle.encode(),1)==original
        proof.update({"exact_original_recovered_by_reversing_one_substitution": True,
                      "unchanged_prefix_bytes": len(before.encode()), "unchanged_prefix_sha256":digest(before.encode()),
                      "unchanged_suffix_bytes": len(after.encode()), "unchanged_suffix_sha256":digest(after.encode()),
                      "replaced_original_declaration": needle, "replacement_sha256":digest(block.encode()),
                      "full_registered_theorem_check": "pending; generation records the source change only"})
    args.output.write_bytes(content)
    report=json.dumps(proof,indent=2)+"\n"
    if args.receipt: args.receipt.write_text(report)
    print(report.rstrip())

if __name__=='__main__':
    main()
