"""Extract complete cheap children of the B3 root and retain their selected minimum."""
from pathlib import Path
import hashlib
import json
import re
import shutil

from generate_linear_plan import LinearTree
from opcode_prefix import encode_prefix


ROOT=Path(__file__).resolve().parents[1]
W=ROOT.parent/"verifier-w20"
BASE=W/"masked-zero-prefix-with281-slices96"
CASE=ROOT/"mathematics/zero-scan-plans/with281.ops"
SELECTED_CAP=1500
sha=lambda x:hashlib.sha256(x).hexdigest()


def min_child():
    text=(ROOT/"certificate/StepSemantics.lean").read_text()
    body=text.split("theorem children_sound ",1)[1].split("end FleetCertificate",1)[0]
    _,body=body.split("  obtain ⟨w⟩ := counterexample\n",1)
    assert body.count("  exact ⟨next⟩")==1
    body=body.replace("  exact ⟨next⟩","  exact ⟨rfl, ⟨next⟩⟩")
    return """
theorem chosen_minimum_child (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State) (cs : List State)
    (accepted : children composite s = some cs) (w : Witness s) :
    ∃ t ∈ cs, t.lower = w.support.min' ⟨w.reserved,w.reserved_mem⟩ + 1 ∧
      Counterexample t := by
"""+body


def canonical(values):
    original=(ROOT/"finite-exclusions/CanonicalInitialSupport.lean").read_text()
    start=original.index("  have large :",original.index("theorem no383_root_split"))
    end=original.index("  by_cases member281 :",start)
    return """
open scoped BigOperators
namespace FleetInitialSupport

/-- Under the original balance, after 127 and 281 the least remaining
    support prime belongs to this explicit five-element list. -/
theorem third_support_prime_when_281 (p : ℕ) (pp : p.Prime) (big : 2 ^ 200 ≤ p)
    (pm : p % 3 = 2) (R : Finset ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (member127 : 127 ∈ R) (member281 : 281 ∈ R) :
    ∃ r ∈ (R.erase 127).erase 281, r ∈ (VALUES : List ℕ) ∧
      ∀ t ∈ (R.erase 127).erase 281, r ≤ t := by
""".replace("VALUES",values)+original[start:end]+"""
  let w := with281_witness p R z pp big primes member127 member281 balance
    member seed_large seed reserve unique
  have shape : w.support = (R.erase 127).erase 281 := rfl
  let he : w.support.Nonempty := ⟨w.reserved,w.reserved_mem⟩
  let r := w.support.min' he
  have in_support : r ∈ w.support := w.support.min'_mem he
  have allowed : r ∈ (VALUES : List ℕ) :=
    FleetCertificate.ForestChunks.with281_minimum_localization w
  refine ⟨r, shape ▸ in_support, allowed, ?_⟩
  intro t ht
  exact w.support.min'_le t (shape.symm ▸ ht)

end FleetInitialSupport
#print axioms FleetInitialSupport.third_support_prime_when_281
""".replace("VALUES",values)


def main():
    raw=(BASE/"probe.lean").read_bytes()
    metadata=json.loads((BASE/"manifest.json").read_text())
    assert sha(raw)==metadata["source_sha256"]=="7167be12269acb89193006d7d1dc6efe7759935e737926bd1f9343f2f78ca67b"
    source=raw.decode()
    template=json.loads((W/"first-root-dichotomy/probe_request.json").read_text())
    assert source.startswith("import Mathlib\n")
    source=source.replace("import Mathlib\n","import "+template["import_module"]+"\n",1)
    start=source.index("private def b0 : State := with281Initial")
    pre=source[:start]
    tree=LinearTree("with281");ops=CASE.read_bytes()
    assert sha(ops)==metadata["program_sha256"] and len(ops)==len(tree.code)
    rows=[dict(index=j,candidate=tree.states[j][0][0],nodes=tree.tails[j]-j,stop=tree.tails[j])
          for j in tree.kids[0]]
    ranking=sorted(rows,key=lambda x:(x["nodes"],x["candidate"]))
    closed=[];total=0
    for row in ranking:
        if total+row["nodes"]>SELECTED_CAP:break
        closed.append(row);total+=row["nodes"]
    survivors=sorted(x["candidate"] for x in rows if x not in closed)
    assert (len(closed),total,survivors)==(12,489,[761,991,1123,1151,1523])
    assert ranking[len(closed)]["nodes"]>SELECTED_CAP
    text=[pre,min_child()]
    rootdef=re.search(r"(?m)^private def b0 : State := with281Initial\nprivate def cb0 := cv b0 \[([^]]+)\]",source)
    assert rootdef
    encoded=list(map(int,rootdef[1].split(",")))
    for idx,row in enumerate(rows):
        assert divmod(encoded[idx],64)==(row["candidate"],tree.states[row["index"]][1]-tree.states[0][1])
    text.append(rootdef[0]+"\n")
    slice_source=source[start:]
    options="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
    chosen_indices=set()
    for row in closed:
        i=row["index"]
        if row["nodes"]<=96:
            r=row["candidate"];a=tree.states[i][1]-tree.states[0][1]
            op=ops[i:tree.tails[i]]
            text.append(f"private def b{i} := child b0 {r} {a}\n"+options+
                f"private theorem hb{i} : Safe b{i} :=\n"+
                f"  (block (decodeOpcodes {len(op)} {encode_prefix(op)}) [b{i}] (by decide +kernel)) b{i} List.mem_cons_self\n")
        else:
            interval=range(i,tree.tails[i])
            for line in slice_source.splitlines():
                match=re.match(r"^private (theorem|def) (?:cb|hb|b)(\d+)\b",line)
                if match and int(match[2]) in interval:
                    text.append((options if match[1]=="theorem" else "")+line+"\n")
            assert any(f"private theorem hb{i} : Safe b{i}" in t for t in text)
        assert not chosen_indices.intersection(range(i,tree.tails[i]))
        chosen_indices.update(range(i,tree.tails[i]))
        text.append(f"#print axioms hb{i}\n")
    assert len(chosen_indices)==total
    ids=[row["index"] for row in closed]
    safe=f"(sg hb{ids[-1]})"
    for i in reversed(ids[:-1]):
        safe=f"(jn (sg hb{i}) {safe})"
    excluded="["+",".join("b"+str(i) for i in ids)+"]"
    vals="["+",".join(map(str,survivors))+"]"
    text.extend([f"private def eliminated : List State := {excluded}\n",
        f"private theorem eliminated_safe : Every eliminated := {safe}\n",
        options+"private theorem original_root_children :\n"+
        "    children W20ShortFactorDispatch.isComposite with281Initial = some cb0 :=\n"+
        "  (childrenCombinedFast_eq W20ShortFactorDispatch.isComposite with281Initial).symm.trans (by decide +kernel)\n",
        options+"private theorem root_partition :\n"+
        f"    cb0.all (fun t => decide (t.lower - 1 ∈ ({vals} : List ℕ) ∨ t ∈ eliminated)) = true := by decide +kernel\n",
        f"""theorem with281_minimum_localization (w : Witness with281Initial) :
    w.support.min' ⟨w.reserved,w.reserved_mem⟩ ∈ ({vals} : List ℕ) := by
  obtain ⟨t, member, lower, bad⟩ := chosen_minimum_child W20ShortFactorDispatch.isComposite
    (@W20ShortFactorDispatch.isComposite_sound) with281Initial cb0 original_root_children w
  have cases' : t.lower - 1 ∈ ({vals} : List ℕ) ∨ t ∈ eliminated :=
    of_decide_eq_true (all_true_of_mem _ _ root_partition member)
  rcases cases' with allowed | impossible
  · simpa only [lower,Nat.add_sub_cancel] using allowed
  · exact (eliminated_safe t impossible bad).elim

#print axioms chosen_minimum_child
#print axioms original_root_children
#print axioms root_partition
#print axioms with281_minimum_localization
end FleetCertificate.ForestChunks
end
"""])
    for name in ("FiniteExclusions","InitialSupport"):
        code=(ROOT/"finite-exclusions"/(name+".lean")).read_text()
        text.append("section\n"+"\n".join(l for l in code.splitlines() if not l.startswith("import "))+"\nend\n")
    text.append(canonical(vals))
    output="\n".join(text).encode()
    out=W/"with281-third-prime-localization"
    out.mkdir(exist_ok=True)
    (out/"probe.lean").write_bytes(output)
    template.update(source_sha256=sha(output),purpose="Prove third-prime localization from the original canonical arithmetic data via 12 complete B3 child subtrees and the actual chosen-minimum witness.",
        requested_helper_axiom_reports=["FleetCertificate.ForestChunks.with281_minimum_localization",
            "FleetInitialSupport.third_support_prime_when_281"])
    (out/"probe_request.json").write_text(json.dumps(template,indent=2)+"\n")
    for name in ("driver.py","probe_driver.py","elan-init.sh"):
        shutil.copyfile(BASE/name,out/name)
    report=dict(status="PREPARED_RESEARCH_LOCALIZATION",parent_source_sha256=sha(raw),
        source_sha256=sha(output),source_bytes=len(output),opcode_sha256=sha(ops),
        root="with281Initial",budget=SELECTED_CAP,complete_closed_states=total,
        excluded_candidates=sorted(x["candidate"] for x in closed),remaining_candidates=survivors,
        root_partition_ranked=ranking,checker_pin=template["checker_commit"],formal_pin=template["formal_commit"],
        exact_import=template["import_module"],kernel_verified=False)
    (out/"manifest.json").write_text(json.dumps(report,indent=2)+"\n")
    print(out,sha(output),len(output))


if __name__=="__main__":
    main()
