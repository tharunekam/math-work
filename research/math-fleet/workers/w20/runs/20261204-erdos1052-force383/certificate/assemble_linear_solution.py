"""Assemble the exact-target linear Budget2048 candidate, or its small research probe.

Both modes retain kernel obligations. Nothing here runs or modifies the official
checker, deploys a workflow, or treats a Python search result as Lean evidence.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
from datetime import datetime, timezone

import assemble_solution as common

ROOT = common.ROOT
F = "finite-exclusions/"
C = "certificate/"
M = "mathematics/"
PLAN = C + "linear-plans/LinearCompactBudget2048.lean"
KERNEL_PREFIX = [
    F + name + ".lean" for name in ["GapAfter383", "RefinedForest", "ReservedTerminalBudget",
    "TerminalTokenCount", "PureTerminalTail", "ResidualStep", "OddTerminalCost",
    "PrimeTokenCount", "DivisorEnumeration", "SuccessorCertificates", "CoarseCutoff",
    "MinimumTerminal", "RoundedProduct", "SeparableTokenBound"]]
KERNEL_COMPONENTS = KERNEL_PREFIX + [
    C + name + ".lean" for name in ["CertificateCore", "CertificateEngine",
    "CertificateBounds", "StateSemantics", "TerminalSemantics", "StepSemantics"]] + [
    M+"LeanCompositeOracle.lean", C+"ChargeSemantics.lean", C+"PureCapSemantics.lean",
    C+"LeafSemantics.lean", C+"CertificateLinear.lean", C+"LinearLeafSemantics.lean",
    C+"CompactPlan.lean"]
DIRECT = [C+"CertificateLinearDirect.lean", C+"LinearDirectSemantics.lean"]
FUSED_DISPATCH = [M+"oracle-threshold/FactorDispatch-short.lean",
                  C+"CertificateChildrenFused.lean", C+"CertificateEagerChildren.lean"]
ROOT_INITIAL = [F+"FiniteExclusions.lean",
                F+"InitialSupport.lean", F+"CanonicalInitialSupport.lean"]

CORE_MARKERS = {
    "PureCapSemantics.lean": ["smallPureExponent_two_le", "mersenne_one_lt", "pure_price_bound",
        "roundedPureFinite_filter", "pure_finite_list_bound", "pure_tail_rounding",
        "pure_refined_product_bound"],
    "LinearLeafSemantics.lean": ["linearWeight_eq", "linearRounded_bound",
        "linear_reciprocal_bound", "linear_two_factors_pay", "linear_cost_covered",
        "Witness.nonpure_linear_bound", "Witness.false_of_nonpure_cap", "leafOKLinear_sound"],
    "LinearDirectSemantics.lean": ["linear_all_intro", "fold_min_le_member", "linearMinimum_le",
        "roundedCharge_checked_of_le", "dyadicFloor_one_lt_of_token",
        "linearChecks_by_construction", "purePriceChecks_by_construction", "leafOKLinearDirect_sound"],
    "CompactPlan.lean": ["checkPlan_root_sound"],
    "ChargeSemantics.lean": ["refinedCharge_le_dyadic_price"],
}


def forest_only(text):
    start = text.index("theorem Witness.refined_forest")
    end = text.index("theorem Witness.nonpure_refined_bound", start)
    return ("open scoped BigOperators Classical\n\nnamespace FleetCertificate\n\n"
            + text[start:end].rstrip() + "\n\nend FleetCertificate\n")


def add_probe_markers(text, names):
    for name in names:
        found = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
        if found is None:
            raise ValueError("Missing marker theorem: " + name)
        after = re.search(r"(?m)^(/-|theorem |def |abbrev |end\b|section\b|namespace |private |set_option |#)",
                          text[found.end():])
        if after is None:
            raise ValueError("Missing declaration boundary after " + name)
        i = found.end() + after.start()
        text = text[:i] + "#print axioms " + name + "\n\n" + text[i:]
    return text


def source_component(name, *, probe, fast=False):
    text, rec = common.sanitize(ROOT / name)
    transform = []
    if name == C+"LeafSemantics.lean":
        text = forest_only(text)
        transform.append("Only Witness.refined_forest and Witness.need_lt_refined_terminals.")
    if fast and name == M+"LeanCompositeOracle.lean":
        lo = text.index("def properFactor (")
        hi = text.index("/--", text.index("theorem properFactor_sound",lo))
        text = "namespace W20CompositeOracle\n\n"+text[lo:hi].rstrip()+"\n\nend W20CompositeOracle\n"
        transform.append("The verified short dispatcher needs only properFactor and properFactor_sound.")
    if fast and name in (C+"CertificateChildrenFused.lean", C+"CertificateEagerChildren.lean"):
        # Take precisely the executable/equality prefix used by Numeric8.
        stop = ("theorem childrenFused_sound" if "Fused" in name else "theorem eagerChildren_sound")
        pre=text[:text.index(stop)].rstrip()
        if pre.endswith("-/"):
            pre=pre[:pre.rindex("/--")].rstrip()
        text=pre+"\n\nend FleetCertificate\n"
        transform.append("Use the independently benchmarked executable/equality prefix; one adapter transports step soundness.")
    if probe:
        markers = CORE_MARKERS.get(Path(name).name, [])
        if markers:
            text = add_probe_markers(text, markers)
            transform.append("Research axiom reports: " + ", ".join(markers))
    return text, {**rec, "selected_bytes":len(text.encode()),
                  "selected_sha256":common.sha(text.encode()),"transform":transform}


def exact_plan(direct,fast=False):
    text, rec = common.sanitize(ROOT / PLAN)
    if fast:
        marker="private def sn0 : State"
        i=text.index(marker)
        numeric_body=text[i:]
        text="""open W20ShortFactorDispatch

namespace FleetCertificate.LinearCompactBudget2048

private theorem certifiedSmallPure : smallPureCheck isComposite = true := by
  decide +kernel

private def certifiedChildren (s : State) : Option (List State) :=
  eagerChildrenWith (childrenFused isComposite) s

private theorem certifiedChildren_sound (s : State) (cs : List State)
    (accepted : certifiedChildren s = some cs) (bad : Counterexample s) :
    ∃ t ∈ cs, Counterexample t := by
  have eq : certifiedChildren s = children isComposite s :=
    (eagerChildrenWith_eq (childrenFused isComposite) s).trans (childrenFused_eq isComposite s)
  exact children_sound isComposite (@W20ShortFactorDispatch.isComposite_sound)
    s cs (eq.symm.trans accepted) bad

private def runPlan (code : List ℕ) (s : State) : Bool :=
  checkPlan (leafOKLinearDirect isComposite) (leafOKLinearDirect isComposite)
    certifiedChildren code [s]

private theorem rootOfPlan (code : List ℕ) (s : State)
    (ok : runPlan code s = true) : ¬ Counterexample s :=
  checkPlan_root_sound Counterexample (leafOKLinearDirect isComposite)
    (leafOKLinearDirect isComposite) certifiedChildren
    (leafOKLinearDirect_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) certifiedSmallPure)
    (leafOKLinearDirect_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) certifiedSmallPure)
    certifiedChildren_sound code s ok

private theorem rootOfChildren (s : State) (cs : List State)
    (eq : certifiedChildren s = some cs) (closed : ∀ t ∈ cs, ¬ Counterexample t) :
    ¬ Counterexample s := by
  intro bad
  obtain ⟨t, ht, next⟩ := certifiedChildren_sound s cs eq bad
  exact closed t ht next

"""+numeric_body
        return text,{**rec,"selected_bytes":len(text.encode()),"selected_sha256":common.sha(text.encode()),
                     "unchanged_state_opcode_theorem_body_sha256":common.sha(numeric_body.encode()),
                     "transform":["Preserve the exact generated Budget2048 state/opcode/composition body.",
                                  "Use short checked proper-factor dispatch, direct linear cap, eager+fused children.",
                                  "Transport actual child list via two proved extensional equalities."]}
    old = "(fun _ h => isComposite_sound h)"
    if text.count(old) != 4:
        raise ValueError("Unexpected oracle-adapter count in generated plan")
    text = text.replace(old, "(@W20CompositeOracle.isComposite_sound)")
    if direct:
        anchor = "private def runPlan"
        once = """private theorem certifiedSmallPure : smallPureCheck isComposite = true := by
  decide +kernel

"""
        text = text.replace(anchor, once+anchor, 1)
        if text.count("leafOKLinear_sound isComposite") != 2:
            raise ValueError("Unexpected number of leaf soundness adapters")
        text = text.replace("leafOKLinear_sound isComposite (@W20CompositeOracle.isComposite_sound)",
                            "leafOKLinearDirect_sound isComposite (@W20CompositeOracle.isComposite_sound) certifiedSmallPure")
        text = re.sub(r"\bleafOKLinear\b", "leafOKLinearDirect", text)
    updated = {**rec, "selected_bytes":len(text.encode()),
               "selected_sha256":common.sha(text.encode()),
               "transform":["Use explicit @W20CompositeOracle.isComposite_sound.",
                          "Use direct linear evaluator with one kernel pure-exponent certificate." if direct
                          else "Retain row-checked linear evaluator."]}
    return text, updated


def section(text):
    return "section\n\n"+text+"\nend\n\n"


def exact_header():
    return f"""import {common.IMPORT_MODULE}

/-!
# The force383 reduction

After removing the forced small primes, a counterexample gives one of two
residual balances. A forest of prime successors bounds each residual Euler
product by its terminal charges. A singleton odd cost is paid at its first
admissible dyadic successor; a composite cost spends two prime occurrences,
each paying half its coarse excess. Pure costs use a finite Mersenne list and
a convergent tail. A preorder plan checks every possible child of each branch.

Target: `{common.TARGET_ID}`.
Canonical base: {common.CHECKER_COMMIT}.
-/

open scoped BigOperators

"""


def research_tail():
    return """
namespace FleetCertificate.LinearIntegration

private def leafState : State :=
  ⟨[2147483647, 67108351, 2096893, 24571, 7927, 3, 3, 127, 281], 127, 2147483648⟩

theorem certifiedSmallPure : smallPureCheck W20CompositeOracle.isComposite = true := by
  decide +kernel
#print axioms certifiedSmallPure

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLeaf : leafOKLinear W20CompositeOracle.isComposite leafState = true := by
  decide +kernel
#print axioms checkedLeaf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directLeaf : leafOKLinearDirect W20CompositeOracle.isComposite leafState = true := by
  decide +kernel
#print axioms directLeaf

private def first := leafOKLinearDirect W20CompositeOracle.isComposite
private def next := children W20CompositeOracle.isComposite

theorem onePlan : checkPlan first first next [0] [leafState] = true := by
  simp only [checkPlan, first, directLeaf] <;> rfl
#print axioms onePlan

theorem onePlan_excludes : ¬ Counterexample leafState := by
  exact checkPlan_root_sound Counterexample first first next
    (leafOKLinearDirect_sound W20CompositeOracle.isComposite
      (@W20CompositeOracle.isComposite_sound) certifiedSmallPure)
    (leafOKLinearDirect_sound W20CompositeOracle.isComposite
      (@W20CompositeOracle.isComposite_sound) certifiedSmallPure)
    (children_sound W20CompositeOracle.isComposite (@W20CompositeOracle.isComposite_sound))
    [0] leafState onePlan
#print axioms onePlan_excludes

end FleetCertificate.LinearIntegration
"""


def assemble(mode):
    probe = mode == "probe"
    fast = mode == "dispatch-fused"
    direct = mode in ("direct","dispatch-fused")
    names = KERNEL_COMPONENTS + (DIRECT if direct or probe else []) + (FUSED_DISPATCH if fast else []) + ([] if probe else ROOT_INITIAL)
    pieces = ["import Mathlib\n\nopen scoped BigOperators\n\n" if probe else exact_header()]
    records = []
    for name in names:
        text, rec = source_component(name,probe=probe,fast=fast)
        pieces.append(section(text))
        records.append(rec)
    if probe:
        pieces.append(research_tail())
    else:
        plan, rec = exact_plan(direct,fast=fast)
        pieces.append(section(plan))
        records.append(rec)
        ns = "FleetCertificate.LinearCompactBudget2048"
        pieces += [common.exact_solution(ns+".no383_initial_absent",ns+".with281_initial_absent")]
    result = "".join(pieces)
    status = "UNVERIFIED_RESEARCH_INTEGRATION" if probe else "UNVERIFIED_ASSEMBLY"
    manifest = {"schema_version":1,"status":status,"mode":mode,
                "assembled_at_utc":datetime.now(timezone.utc).isoformat(),
                "source_sha256":common.sha(result.encode()),"source_bytes":len(result.encode()),
                "target_id":common.TARGET_ID,"target_type":common.TARGET_TYPE,
                "first_import":"Mathlib" if probe else common.IMPORT_MODULE,
                "checker_commit":common.CHECKER_COMMIT,"formal_commit":common.FORMAL_COMMIT,
                "immediate_prerequisite_git_blob":common.PREREQUISITE_BLOB,
                "components":records,"scope_isolation":True,"compiler_checked":False,
                "official_lint_run":False,"exact_target_acceptance":False,
                "upstream_submitted":False,"upstream_merged":False}
    if not probe:
        manifest.update(static_screen=common.static_checks(result),
            remaining_size_bytes=common.LIMIT-len(result.encode()),
            upstream_path="proofs/"+common.TARGET_ID+".lean",plan_partition_budget=2048)
    return result,manifest


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mode",choices=["rows","direct","dispatch-fused","probe"],default="rows")
    ap.add_argument("--output-directory",type=Path)
    a=ap.parse_args()
    source, manifest = assemble(a.mode)
    directory = a.output_directory or (ROOT.parent/"verifier-w20"/"linear-integration" if
        a.mode=="probe" else ROOT/"assembled"/("linear2048-"+a.mode))
    directory.mkdir(parents=True,exist_ok=True)
    path = directory/("probe.lean" if a.mode=="probe" else "proof.lean")
    path.write_text(source)
    (directory/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    if a.mode=="probe":
        old=json.loads((ROOT.parent/"verifier-w20"/"probe_request.json").read_text())
        for k in list(old):
            if k not in {"schema_version","mode","checker_commit","formal_commit","target_id",
                "source_input","source_sha256","import_module","timeout_seconds","expected_prerequisite",
                "purpose","exact_target_import_module","inspect_target_inventory"}:
                del old[k]
        old.update(source_sha256=manifest["source_sha256"],import_module="Mathlib",
            timeout_seconds=900,inspect_target_inventory=False,
            helper_sources=[{"file":r["file"],"bytes":r["raw_bytes"],"sha256":r["raw_sha256"]}
                            for r in manifest["components"]],
            purpose="Research-only pure/linear/direct semantics, one actual nine-token leaf and one checked singleton plan; no whole-root or target claim.")
        (directory/"probe_request.json").write_text(json.dumps(old,indent=2)+"\n")
    print(a.mode,manifest["source_bytes"],manifest["source_sha256"])


if __name__=="__main__":
    main()
