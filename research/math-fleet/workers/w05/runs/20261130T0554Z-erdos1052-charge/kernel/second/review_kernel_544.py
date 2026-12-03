"""Pin the second standalone kernel milestone after the actual 544-row verdict."""
from hashlib import sha256
from pathlib import Path
import json
import re

from review_kernel_milestone import ALLOWED, axiom_report

HERE=Path(__file__).resolve().parent
WORK=HERE.parent
SESSION=WORK.parent
FORMAL=SESSION/"erdos-charge-formal"
TARGET="Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H2"
GENERIC="generic-fused-cutoff-02"
SAMPLE="calibration-block-fused-cutoff-544-01"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def checked(stem,expected_hash):
    result=FORMAL/(stem+".json")
    log=FORMAL/(stem+".log")
    r=json.loads(result.read_text())
    snapshot=FORMAL/"snapshots"/(stem+".lean")
    source=snapshot.read_text()
    actual_log=log.read_text()
    assert Path(r["source"]).resolve()==snapshot.resolve()
    assert r["exit_code"]==0 and r["source_sha256"]==digest(snapshot)==expected_hash
    assert r["source_bytes"]==snapshot.stat().st_size
    assert not re.search(r"\berror:|sorryAx|nativeDecide",actual_log)
    requested=re.findall(r"^#print axioms (\w+)\s*$",source,re.M)
    audited=axiom_report(actual_log)
    assert set(requested)==set(audited)
    assert all(set(xs)<=ALLOWED for xs in audited.values())
    return {"run":stem,"snapshot":snapshot.name,"source_bytes":snapshot.stat().st_size,"source_sha256":digest(snapshot),
            "receipt_sha256":digest(result),"log_sha256":digest(log),"exit_code":r["exit_code"],
            "elapsed_seconds":r["elapsed_seconds"],"peak_rss_kib":r["peak_child_rss_kib"],"started_utc":r["started_at"],
            "ended_utc":r["ended_at"],"distinct_printed_theorems":len(audited),"axiom_report":audited},source,actual_log


def main():
    generic,gen,_=checked(GENERIC,"4df8d0f8118bd51268e8af65d3ba2a94cd19c27763f1fdd526a618efbbd22b51")
    sample,src,log=checked(SAMPLE,"ff514c517332ce0bfdd2d688be5e345c9d63fa5ae431c051340f6094b0407498")
    old=(FORMAL/"snapshots/generic-fused-cutoff-01.lean").read_text()
    for a,b in [
        ("      simp only [foldChargeSubsets, skipped, Option.bind] at run\n    | some mid =>",
         "      simp only [foldChargeSubsets, skipped, Option.bind] at run\n      cases run\n    | some mid =>"),
        ("    simp only [if_pos rfl, Nat.mul_zero, Nat.zero_le, and_true, min_le_iff]",
         "    change min (H + 1) 2 ≤ q ↔ H < q ∨ 2 ≤ q ∧ 0 ≤ (q - 1) * B * amount\n    simp only [Nat.zero_le, and_true, min_le_iff]")]:
        assert old.count(a)==1
        old=old.replace(a,b)
    assert old==gen
    split=gen.rindex("end Erdos1052ChargeCertificate")
    assert src.startswith(gen[:split]) and src.endswith(gen[split:])
    footer=src[split:-len(gen[split:])]
    assert re.fullmatch(r"\s*set_option maxHeartbeats 100000000 in\s+set_option maxRecDepth 100000 in\s+"
                        r"private theorem calibration544Check\s*:\s*replayChargeListForced 40 3967 140737488355328 "
                        r"\[43,67,103,127,157,3967\] 724 = some 27659 := by\s+decide \+kernel\s+"
                        r"private theorem calibration544Supported : Supported 40 3967 140737488355328 \{43,67,103,127,157,3967\} :=\s+"
                        r"replayChargeListForced_sound 40 3967 140737488355328 \[43,67,103,127,157,3967\] 724 27659 calibration544Check\s+"
                        r"#print axioms calibration544Check\s+#print axioms calibration544Supported\s*",footer)
    assert set(sample["axiom_report"])==set(generic["axiom_report"])|{"calibration544Check","calibration544Supported"}
    for key,values in generic["axiom_report"].items():
        assert sample["axiom_report"][key]==values
    assert all(set(sample["axiom_report"][k])==ALLOWED for k in ("calibration544Check","calibration544Supported"))
    match=re.search(r"type checking took ([\d.]+)s\n'[^']*\.calibration544Check' depends",log)
    assert match
    sample["kernel_typecheck_seconds"]=float(match[1])
    parent=(WORK/"CANDIDATE-PARENT.lean").read_text()
    h2="def H2 : Prop :="+parent.split("def H2 : Prop :=",1)[1].split("\n\n/--",1)[0]
    assert sha256(h2.encode()).hexdigest()=="680c94e596ac8a61de6e04b46a1d9b0d26321e552527439684d02b2fd4879438"
    assert gen.startswith("import Mathlib\n") and src.count(h2)==1
    foundation=SESSION/"erdos1052-soundness/FiniteChargeSoundStrictFusedCutoff.lean"
    body=foundation.read_text().split("\n",1)[1].rsplit("end Erdos1052ChargeCertificate",1)[0]
    assert gen.count(body)==1
    parts=[WORK/"compact/block4096/ChargeWitnessData.lean.inc",WORK/"compact/block4096/ChargeDecoder.lean.inc",
           WORK/"compact/block4096/CompactCompositeDivisors.lean.inc",FORMAL/"MersenneGuard.lean.inc",
           SESSION/"erdos1052-soundness/ChargeBudgetCrossFused.lean.inc",HERE/"ChargeTraversalNat.lean.inc",
           HERE/"ChargeTraversalNatSound.lean.inc",SESSION/"erdos1052-soundness/ForceEvaluation.lean.inc",
           SESSION/"erdos1052-soundness/ListReplay.lean.inc"]
    assert all(gen.count(p.read_text())==1 for p in parts)
    native_path=HERE/"FUSED-CUTOFF-INDEPENDENT.json"
    native=json.loads(native_path.read_text())
    assert native["root_end"]==978910 and native["counts"]["charged_rows"]==20960
    assert native["544_row_subtree_start_end_count"]==[724,27659,544]
    report={"target":TARGET,"authorized_repository":"tharunekam/open-math-agents",
            "generic":generic,"subtree":sample,"depth":40,"b":3967,"D":140737488355328,"X":[43,67,103,127,157,3967],
            "start_bit":724,"end_bit":27659,"bits":27659-724,"charged_rows":544,
            "earlier_disjoint_calibration":{"charged_rows":128,"start_bit":390662,"end_bit":397577,
                "research_checkpoint_commit":"834278509098198265a90b843f83d0683cc227f5"},
            "fixture":{"source_import":"Mathlib","copied_H2_sha256":sha256(h2.encode()).hexdigest(),"copied_H2_bytes":len(h2.encode()),
                       "parent_blob":"10ddafaf0e5e54fba768abc5f9d6787fda938f4c","actual_catalog_import_used":False},
            "generic_proof_only_fixes":["cases run eliminates the impossible none=some branch in subset coverage",
                                        "The N=0 boundary proof states the reduced natural min inequality before simp and omega"],
            "generic01_to_generic02_executable_byte_changes":0,
            "544_addition_to_generic02":"Only the direct decide +kernel equality, its application of replayChargeListForced_sound, local computation limits and two axiom-print commands.",
            "foundation_sha256":digest(foundation),"components":{str(p.relative_to(SESSION)):digest(p) for p in parts},
            "independent_native_review_sha256":digest(native_path),"full_native_end":native["root_end"],
            "full_native_payment_stops_compared":native["counts"]["checked_payment_stop_decisions"],
            "full_native_ordered_payment_subsets":native["counts"]["payment_ordered_subsets"],
            "full_native_ordered_transition_subsets":native["counts"]["transition_ordered_subsets"],
            "full_root_kernel_verdict":None,"official_checker_verdict":None,"same_repository_PR":None,"merge":None,"credit":None,
            "publication_scope":"The candidate is a single H2 step. The authorized main-base prerequisite and CONTROL URL configuration are separately recorded in the fork preflight handoff."}
    output=HERE/"KERNEL-544-MILESTONE-REVIEW.json"
    output.write_text(json.dumps(report,indent=2)+"\n")
    md=f"""# Erdős 1052 H2 kernel checkpoint

Lean verified a 544-row subtree of the proposed 20,960-row charge certificate. At depth 40, bound 3,967, integer parameter 140,737,488,355,328 and factors {{43, 67, 103, 127, 157, 3,967}}, the kernel proved that the cursor advances from 724 to 27,659. It then proved the corresponding mathematical `Supported` statement. The earlier 128-row checkpoint covers a separate interval beginning at 390,662.

| Checked source | Kernel check for the 544-row equality | Total wall time | Peak RSS |
| --- | ---: | ---: | ---: |
| Generic fused traversal and cutoff proof | — | {generic["elapsed_seconds"]:.3f} s | {generic["peak_rss_kib"]:,} KiB |
| Generic proof with the 544-row subtree | {sample["kernel_typecheck_seconds"]:.1f} s | {sample["elapsed_seconds"]:.3f} s | {sample["peak_rss_kib"]:,} KiB |

The 396,042-byte subtree source has SHA-256 `{sample["source_sha256"]}`. Its computation and support theorem both reported `propext`, `Classical.choice` and `Quot.sound`. All {sample["distinct_printed_theorems"]} distinct printed theorem audits used only these allowed axioms. The receipt and log hashes are in `KERNEL-544-MILESTONE-REVIEW.json`.

The generic source fixed two local proof obligations. An impossible option equality discharges the empty branch of subset traversal. The zero-numerator case reduces to an explicit natural-number inequality for the payment threshold. The independent audit checked that the executable definitions were byte-identical across these two proof edits. A full native replay of the optimized traversal separately matched every one of the 731,901 payment stopping decisions and consumed all 978,910 certificate bits.

The fixture imports Mathlib and includes the exact 1,284-byte H2 statement. Checking the entire depth-46 root against the actual catalog import and the unchanged official checker remains pending. The authorized repository is `tharunekam/open-math-agents`. No PR, merge or leaderboard credit is recorded for this candidate.
"""
    md_path=HERE/"KERNEL-544-MILESTONE.md"
    md_path.write_text(md)
    print(json.dumps({"review":digest(output),"markdown":digest(md_path),"generic_distinct_theorems":generic["distinct_printed_theorems"],
                      "sample_distinct_theorems":sample["distinct_printed_theorems"],"seconds":sample["kernel_typecheck_seconds"]}))


if __name__=="__main__":
    main()
