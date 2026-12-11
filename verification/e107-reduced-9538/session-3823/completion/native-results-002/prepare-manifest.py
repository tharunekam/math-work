#!/usr/bin/env python3
"""Bind the authenticated prior components and generate finite assembly source.

Read-only with respect to Git. This does not run Lean or assert acceptance of
the generated assembly. All output belongs to the session's claimed paths.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
INPUT = HERE / "inputs"
OUT = ROOT / "lemmas/E107SemanticAssembly3823"
PIN = "2c5ca191a5326ece13f334c262bce79f8d816863"
CLAIM = "4780332b8ddf9accee67f5e901a8ac170d71a563"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def git_source(path):
    return subprocess.check_output(["git", "show", PIN + ":" + path], cwd=ROOT)


manifest = json.loads((INPUT / "manifest.json").read_text())
for item in manifest["files"]:
    data = (INPUT / item["copy"]).read_bytes()
    assert len(data) == item["bytes"] and sha(data) == item["sha256"]
    assert blob(data) == item["git_blob"]

coverage = json.loads((INPUT / "coverage.json").read_text())
copy_receipt = json.loads((INPUT / "copy-receipt.json").read_text())
receipts = {key: json.loads((INPUT / (key + "-receipt.json")).read_text())
            for key in ["bounded", "mask", "support"]}
authentication = json.loads((INPUT / "support-authentication.json").read_text())
assert authentication["status"] == "authenticated"
assert copy_receipt["all_requested_passed"]
assert all(r["state"] == "accepted" for r in receipts.values())

copy_indices = coverage["prior_direct33_indices"]
mask_indices = coverage["prior_mask5_indices"]
support_indices = coverage["newly_authenticated_support_indices"]
prior_indices = coverage["distinct_proved_direct_indices"]
remaining_indices = coverage["remaining_direct_indices"]
assert copy_indices == copy_receipt["indices"]
assert receipts["bounded"]["index"] == coverage["prior_bounded_index"] == 373
assert mask_indices == receipts["mask"]["indices"]
assert support_indices == receipts["support"]["indices"]
assert len(copy_indices) == 33 and len(mask_indices) == 5 and len(support_indices) == 146
assert sorted(set(copy_indices) & set(support_indices)) == [60, 63, 905]
assert prior_indices == sorted(set(copy_indices + [373] + mask_indices + support_indices))
assert remaining_indices == sorted(set(range(990)) - set(prior_indices))
assert len(prior_indices) == 182 and len(remaining_indices) == 808

# All shared original source identities must agree across the accepted receipts.
bindings = {}
for kind, receipt in receipts.items():
    for row in receipt["sources"]:
        item = {key: row[key] for key in ["module", "path", "sha256", "git_blob", "bytes"]}
        if item["module"] in bindings:
            assert bindings[item["module"]] == item, (kind, item["module"])
        else:
            bindings[item["module"]] = item
for row in authentication["source_git_bindings"]:
    assert row["module"] in bindings
    for key in ["path", "sha256", "git_blob", "bytes"]:
        assert row[key] == bindings[row["module"]][key], (row["module"], key)
for row in copy_receipt["checks"]:
    module = row["module"]
    path = "verification/e107-reduced-9538/session-b95b/numeric/copy-batch/" + module + ".lean"
    data = git_source(path)
    assert sha(data) == row["source_sha256"] and len(data) == row["bytes"]
    item = {"module": module, "path": path, "sha256": sha(data),
            "git_blob": blob(data), "bytes": len(data)}
    if module in bindings:
        assert bindings[module] == item
    else:
        bindings[module] = item

common = ["ChunkCore"] + ["Block" + str(i) for i in range(49)] + [
    "Symbolic", "Bridge", "BoundCore", "CopyCore", "E107MaskCutA639"]
prior = ["Copy" + str(i) for i in copy_indices] + ["CopyBatch", "E107Bounded373A639",
    "E107MaskSampleA639", "E107SupportCoreA639", "E107SupportShortA639"]
assert len(common) == 55 and len(prior) == 38 and len(bindings) == 93
sources = []
for module in common + prior:
    item = bindings[module]
    data = git_source(item["path"])
    assert len(data) == item["bytes"] and sha(data) == item["sha256"]
    assert blob(data) == item["git_blob"]
    text = data.decode()
    imports = re.findall(r"^import\s+(\S+)\s*$", text, re.M)
    reports = re.findall(r"^#print axioms (\S+)\s*$", text, re.M)
    sources.append({**item, "source_kind": "git", "source_ref": PIN,
                    "imports": imports, "inline_reports": reports,
                    "group": "common" if module in common else "prior"})


def lean_list(items):
    lines = []
    for i in range(0, len(items), 24):
        lines.append("  " + ", ".join(map(str, items[i:i+24])))
    return "[\n" + ",\n".join(lines) + "]"


header = """/-!
Session sess-20261211-2010-3823: source-coherent assembly of existing E107 cases.
Original proof credit remains with W9061580, W9061629, b95b, 92ea and a639;
da78 authenticated the original support-146 archive without changing proofs.
This session binds the shared source definitions and assembles their exports.
See verification/e107-reduced-9538/session-3823/completion/ for exact provenance.
This is a local Init-only research component, not official target acceptance.
-/

"""

coverage_source = "import Init\n\n" + header + "namespace E107SemanticAssembly3823\n\n"
for name, items in [("copyIndices", copy_indices), ("maskIndices", mask_indices),
                    ("supportIndices", support_indices), ("priorIndices", prior_indices),
                    ("remainingIndices", remaining_indices)]:
    coverage_source += "def " + name + " : List Nat := " + lean_list(items) + "\n\n"
coverage_source += """
theorem prior_length : priorIndices.length = 182 := by decide +kernel
theorem prior_nodup : priorIndices.Nodup := by decide +kernel
theorem remaining_length : remainingIndices.length = 808 := by decide +kernel

theorem remaining_filter :
    remainingIndices = (List.range 990).filter (fun i => !priorIndices.contains i) := by
  decide +kernel

theorem remaining_nodup : remainingIndices.Nodup := by
  rw [remaining_filter]
  exact List.Pairwise.filter _ List.nodup_range

theorem prior_components : ∀ i ∈ priorIndices,
    i ∈ copyIndices ∨ i = 373 ∨ i ∈ maskIndices ∨ i ∈ supportIndices := by
  decide +kernel

theorem prior_remaining_disjoint : ∀ i ∈ priorIndices, i ∉ remainingIndices := by
  intro i hi hr
  rw [remaining_filter] at hr
  have hn := (List.mem_filter.mp hr).2
  simpa [hi] using hn

theorem covers_990 : ∀ i : Fin 990, i.val ∈ priorIndices ∨ i.val ∈ remainingIndices := by
  intro i
  by_cases hp : i.val ∈ priorIndices
  · exact Or.inl hp
  · apply Or.inr
    rw [remaining_filter, List.mem_filter]
    exact ⟨List.mem_range.mpr i.isLt, by simpa using hp⟩

#print axioms prior_length
#print axioms prior_nodup
#print axioms remaining_length
#print axioms remaining_filter
#print axioms remaining_nodup
#print axioms prior_components
#print axioms prior_remaining_disjoint
#print axioms covers_990
end E107SemanticAssembly3823
"""

cases_source = """import CopyBatch
import E107Bounded373A639
import E107MaskSampleA639
import E107SupportShortA639
import lemmas.E107SemanticAssembly3823.ComplementCoverage

""" + header + """namespace E107SemanticAssembly3823

/-- The 182 distinct prior semantic cases, on the original shared CopyCore. -/
theorem priorRefuted (i : Nat) (hi : i ∈ priorIndices) : E107Copy91.Refuted i := by
  rcases prior_components i hi with h | h | h | h
  · exact E107Copy91.allChecked i h
  · subst i
    exact E107Bounded373A639.refuted
  · exact E107MaskSampleA639.refuted i h
  · exact E107SupportShortA639.refuted i h

#print axioms E107Copy91.allChecked
#print axioms E107Bounded373A639.refuted
#print axioms E107MaskSampleA639.refuted
#print axioms E107SupportShortA639.refuted
#print axioms priorRefuted
end E107SemanticAssembly3823
"""

contract_source = "import lemmas.E107SemanticAssembly3823.ComplementCases\n\n" + header + """namespace E107SemanticAssembly3823.ComplementContract

/-- Independent literal statement; its domain is not inferred from priorRefuted. -/
theorem refuted : ∀ i ∈ (""" + lean_list(prior_indices) + """ : List Nat), E107Copy91.Refuted i :=
  E107SemanticAssembly3823.priorRefuted

#print axioms refuted
end E107SemanticAssembly3823.ComplementContract
"""

conditional_source = """import lemmas.E107SemanticAssembly3823.ComplementCases
import lemmas.E107SemanticAssembly3823.SemanticAssembly

""" + header + """namespace E107SemanticAssembly3823

/-- Completeness remains conditional on the exact complementary 808 indices. -/
theorem all990Refuted_of_remaining
    (remainingCases : ∀ i ∈ remainingIndices, E107Copy91.Refuted i) :
    ∀ i : Fin 990, E107Copy91.Refuted i.val := by
  intro i
  rcases covers_990 i with prior | remaining
  · exact priorRefuted i.val prior
  · exact remainingCases i.val remaining

theorem rows_false_of_remaining
    (remainingCases : ∀ i ∈ remainingIndices, E107Copy91.Refuted i) :
    ∀ h : OMA.E107ReachBridge.Table, OMA.E107ReachBridge.RowLaws h → False :=
  rows_false_of_all_refuted (all990Refuted_of_remaining remainingCases)

theorem registered_H2_of_remaining
    (remainingCases : ∀ i ∈ remainingIndices, E107Copy91.Refuted i) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  registered_H2_of_all_refuted (all990Refuted_of_remaining remainingCases)

#print axioms all990Refuted_of_remaining
#print axioms rows_false_of_remaining
#print axioms registered_H2_of_remaining
end E107SemanticAssembly3823
"""
owned = {"ComplementCoverage": coverage_source, "ComplementCases": cases_source,
         "ComplementContract": contract_source, "CompleteFromRemaining": conditional_source}
for name, text in owned.items():
    path = OUT / (name + ".lean")
    path.write_text(text)
    if name.startswith("Complement"):
        data = text.encode()
        sources.append({"module": "lemmas.E107SemanticAssembly3823." + name,
                        "path": str(path.relative_to(ROOT)), "source_kind": "worktree",
                        "sha256": sha(data), "git_blob": blob(data), "bytes": len(data),
                        "imports": re.findall(r"^import\s+(\S+)\s*$", text, re.M),
                        "inline_reports": re.findall(r"^#print axioms (\S+)\s*$", text, re.M),
                        "group": "assembly"})

# Check the small finite-coverage proof before starting any expensive case module.
coverage_row = next(row for row in sources if row["module"].endswith(".ComplementCoverage"))
sources.remove(coverage_row)
sources.insert(len(common), coverage_row)

seen = {"Init"}
for row in sources:
    assert all(i in seen for i in row["imports"]), (row["module"], row["imports"], seen)
    seen.add(row["module"])

config = {
    "schema": "e107-complement-source-bound-v1", "session_id": "sess-20261211-2010-3823",
    "status": "prepared; fresh common-base complement verification is pending",
    "source_ref": PIN, "claim_checkpoint": CLAIM, "claim": "assemble_direct_refuted_990_3823",
    "compiler_version": "4.33.1", "compiler_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "lean_binary_sha256": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker_binary_sha256": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
    "compiler_flags": ["-j1", "-s65536", "-M3500", "-DElab.async=false", "-DwarningAsError=true"],
    "new_source_flags": ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"],
    "common_module_count": len(common), "prior_module_count": len(prior),
    "coverage_count": len(prior_indices), "indices": prior_indices,
    "support_overlap": [60, 63, 905],
    "contract": "lemmas.E107SemanticAssembly3823.ComplementContract",
    "contract_declaration": "E107SemanticAssembly3823.ComplementContract.refuted",
    "registered_target_acceptance_claimed": False,
    "support_archive_reauthentication_claimed": False,
    "support_authentication": {"path": "verification/e107-reduced-9538/session-da78/support146-reconciliation/authentication.json",
        "source_ref": CLAIM, "sha256": sha((INPUT / "support-authentication.json").read_bytes()),
        "run_id": 48468653106, "proof_author_session": "sess-20261210-0037-a639"},
    "sources": sources
}
(HERE / "config.json").write_text(json.dumps(config, indent=2) + "\n")
(HERE / "source-plan.json").write_text(json.dumps({
    "session_id": config["session_id"], "status": config["status"],
    "new_sources": [{"path": str((OUT / (n + ".lean")).relative_to(ROOT)),
        "sha256": sha(t.encode()), "bytes": len(t.encode())} for n, t in owned.items()],
    "common_sources": len(common), "prior_sources": len(prior),
    "new_component_sources": 3, "complete_from_remaining_status": "draft; compilation pending complement",
    "no_unconditional_all990_theorem_written": True}, indent=2) + "\n")
print(json.dumps({"status": config["status"], "module_count": len(sources),
    "config_sha256": sha((HERE / "config.json").read_bytes()),
    "new_sources": list(owned)}, indent=2))
