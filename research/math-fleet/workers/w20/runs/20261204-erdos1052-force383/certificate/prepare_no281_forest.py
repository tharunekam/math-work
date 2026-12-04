"""Prepare the complete 6,889-node no281 root as an isolated research packet."""
from pathlib import Path
import argparse, hashlib, json, re, shutil

import assemble_linear_solution as asm
from generate_forest_chunks import emit, HEADER
from generate_linear_plan import LinearTree


PROOF_HEADER = """namespace FleetCertificate.ForestChunks
open W20ShortFactorDispatch
private def Safe (s : State) : Prop := ¬ Counterexample s
private def Every (xs : List State) : Prop := ∀ s ∈ xs, Safe s
private theorem singleton {s : State} (h : Safe s) : Every [s] := by
  intro t ht
  rcases List.mem_singleton.mp ht with rfl
  exact h
private theorem join {xs ys : List State} (a : Every xs) (b : Every ys) :
    Every (xs ++ ys) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact a s h
  · exact b s h
private def B := eagerChildrenWith (childrenFused isComposite)
private def L := leafOKLinearDirect isComposite
private theorem B_sound (s : State) (cs : List State)
    (accepted : B s = some cs) (bad : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have eq : B s = children isComposite s :=
    (eagerChildrenWith_eq (childrenFused isComposite) s).trans (childrenFused_eq isComposite s)
  exact children_sound isComposite (@W20ShortFactorDispatch.isComposite_sound)
    s cs (eq.symm.trans accepted) bad
private theorem sm : smallPureCheck isComposite = true := by decide +kernel
private theorem block (ops : List ℕ) (xs : List State)
    (h : checkPlan L L B ops xs = true) : Every xs :=
  checkPlan_sound Counterexample L L B
    (leafOKLinearDirect_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) sm)
    (leafOKLinearDirect_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) sm)
    B_sound ops xs h
private theorem split (s : State) {xs : List State} (h : Every xs)
    (v : B s = some xs) : Safe s := by
  intro bad
  obtain ⟨t, ht, next⟩ := B_sound s xs v bad
  exact h t ht next
#print axioms singleton
#print axioms join
#print axioms B_sound
#print axioms sm
#print axioms block
#print axioms split
"""


def sha(x):return hashlib.sha256(x).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--limit",type=int,default=256)
    ap.add_argument("--output",type=Path)
    args=ap.parse_args()
    tree=LinearTree("no281")
    assert len(tree.code)==6889
    raw,stats=emit([tree],args.limit)
    assert raw.decode().startswith(HEADER)
    body=raw.decode()[len(HEADER):]
    assert "with281_initial_absent" not in body and body.count("no383_initial_absent")==1
    forest_lines=[];ng=nb=0
    for line in body.splitlines():
        forest_lines.append(line)
        if m:=re.match(r"private theorem (ga\d+) : Every",line):
            if ng%8==0:forest_lines.append("#print axioms "+m[1])
            ng+=1
        if m:=re.match(r"private theorem (ha\d+) : Safe",line):
            if nb%8==0:forest_lines.append("#print axioms "+m[1])
            nb+=1
        if line.startswith("theorem no383_initial_absent"):
            forest_lines.append("#print axioms no383_initial_absent")
    expected=stats["roots"][0]
    assert (ng,nb)==(expected["forest_obligations"],expected["branch_obligations"])
    assert expected["covered_nodes"]==len(tree.code)
    records=[];pieces=["import Mathlib\n\nopen scoped BigOperators\n\n"]
    for path in asm.KERNEL_COMPONENTS+asm.DIRECT+asm.FUSED_DISPATCH:
        text,rec=asm.source_component(path,probe=False,fast=True)
        pieces.append(asm.section(text));records.append(rec)
    pieces += ["#print axioms FleetCertificate.leafOKLinearDirect_sound\n",
               "#print axioms W20ShortFactorDispatch.isComposite_sound\n",
               PROOF_HEADER,"\n".join(forest_lines),"\n"]
    source="".join(pieces).encode()
    directory=args.output or asm.ROOT.parent/"verifier-w20"/("no281-forest-"+str(args.limit))
    directory.mkdir(parents=True,exist_ok=True)
    (directory/"probe.lean").write_bytes(source)
    manifest=dict(status="COMPLETE_ROOT_PROGRAM_PREPARED_NOT_KERNEL_CHECKED",root="no281",
        conclusion="¬ FleetCertificate.Counterexample FleetCertificate.no383Initial",
        source_bytes=len(source),source_sha256=sha(source),component_records=records,
        full_preorder_nodes=len(tree.code),full_preorder_sha256=tree.digest,
        raw_generated_forest_sha256=stats["sha256"],generated_body_sha256=sha(body.encode()),
        grouping=expected,group_limit=args.limit,
        coverage="Every quantifies over every pending state; join covers append; split checks the full ordered children equality. The opcode and state declarations are unchanged from generate_forest_chunks.py; reports after every eighth obligation are diagnostic only.",
        check_target=False,whole_root_kernel_accepted=False)
    (directory/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    template=asm.ROOT.parent/"verifier-w20"/"linear-integration"
    req=json.loads((template/"probe_request.json").read_text())
    req.update(source_sha256=sha(source),timeout_seconds=1800,helper_sources=[
        {"file":r["file"],"bytes":r["raw_bytes"],"sha256":r["raw_sha256"]} for r in records],
        purpose=f"Research-only full no281 root, {len(tree.code)} nodes; short proper factors, verified Direct leaf and eager/fused children; maximum forest {args.limit}. No exact target or second-root claim.")
    (directory/"probe_request.json").write_text(json.dumps(req,indent=2)+"\n")
    for f in ("driver.py","probe_driver.py","elan-init.sh"):shutil.copyfile(template/f,directory/f)
    print(json.dumps({k:manifest[k] for k in ("source_bytes","source_sha256","full_preorder_nodes","grouping")}))

if __name__=="__main__":main()
