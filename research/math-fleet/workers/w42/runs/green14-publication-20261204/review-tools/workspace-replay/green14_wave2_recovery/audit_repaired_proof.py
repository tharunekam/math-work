"""Independently verify one proof receipt from the repaired wave-two matrix."""
import argparse
import hashlib
import json
import runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HELP = runpy.run_path(str(ROOT / "green14_optimized_receipts/audit.py"))
read, sha, check = (HELP[k] for k in ("read", "sha", "check"))
RUN = 47434820078
HEAD = "6e5bd371b009791f4c2caa693eaba8f593280cde"
DEST = ROOT / "green14_wave2_recovery" / f"run-{RUN}/attempt-1"
PINS = read(ROOT / "green14_wave2_check_validation/independent-final-transport-review.json")
PRIOR = ROOT / "green14_reductions_47419482109/artifact"
GATE = read(DEST / "independent-reduction-gate.json")
check(sha(DEST / "independent-reduction-gate.json") == "dacab1ca1f38109eb2ee3a9002e40d050127315ca77e0b19a1623128323464c6", "gate audit changed")
check(GATE["run"] == RUN and GATE["attempt"] == 1 and GATE["request_commit"] == HEAD
      and GATE["all_six_independently_audited"] and GATE["distinct_final_nonces"] == 6
      and GATE["proof_matrix_jobs_observed"] == 18, "six-job gate differs")
MATRIX = {int(j["name"].rsplit(" ", 1)[1]):j["id"] for j in read(DEST / "matrix-jobs.json")["jobs"] if j["name"].startswith("Green14 proof receipt ")}
check(len(MATRIX) == 18, "proof matrix mismatch")


def audit(seq):
    label = str(seq)
    local = DEST / label
    output = local / "artifact"
    artifact = read(local / "artifact-meta.json")
    check(artifact["name"] == f"green14-wave2-proofs-{seq}-{RUN}-{HEAD}-1"
          and artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD,
          "artifact belongs to another job, attempt or request")
    archive = local / "artifact.zip"
    check(archive.stat().st_size == artifact["size_in_bytes"] and artifact["digest"] == "sha256:" + sha(archive),
          "GitHub archive digest differs")
    inventory = HELP["extract_zip"](archive, output)
    for name, pin in {"workflow.yml":"workflow_sha256", "request.json":"request_sha256", "check.py":"driver_sha256"}.items():
        check(inventory[name] == PINS[pin], "different workflow, request or driver")
    req = read(output / "request.json")
    row = next(r for r in req["proofs"] if r["original_receipt"] == seq)
    expected = row["expected_lint"]
    path = row["path"]
    summary = read(output / "summary.json")
    unit = output / label
    entry = read(unit / "summary.json")
    verdict = read(unit / "verdict.json")
    lint = read(unit / "lint.stdout.log")
    check(summary["official_checked"] and summary["evidence_commit"] == HEAD and int(summary["attempt"]) == 1
          and int(summary["run"]) == RUN and summary["stage"] == "proofs" and summary["receipt"] == seq
          and summary["status"] == "accepted" and summary["files"] == [entry], "final summary differs")
    check(entry["accepted"] and entry["original_receipt"] == seq and entry["target"] == expected["target"]
          and entry["theorem"] == expected["theorem"]
          and entry["verdict_sha256"] == sha(unit / "verdict.json"), "file summary differs")
    source = (unit / "source.lean").read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    check(blob == row["git_blob"] and len(source) == row["bytes"]
          and sha(unit / "source.lean") == entry["sha256"] == row["sha256"], "wrong verified source")
    check(all(verdict[k] == lint[k] == v for k,v in expected.items()) and lint["ok"] and not verdict["errors"]
          and verdict["polarity"] == "proof" and verdict["kind"] == "known"
          and verdict["verdict"] == "accepted" and verdict["reason"] ==
          "kernel accepted; axioms within propext, Classical.choice, Quot.sound", "obligation or verdict differs")
    nonce, axioms = HELP["audit_nonce"](verdict["log"], expected["theorem"])
    check(nonce == entry["audit_nonce"] and set(axioms) == set(entry["axioms"]) == set(row["expected_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
          "nonce-bound axiom report differs")
    runner = "/home/runner/work/math-work/math-work"
    official = read(unit / "official-check.invocation.json")
    lint_inv = read(unit / "lint.invocation.json")
    check(official["argv"] == ["bash", "tools/check.sh", path, f"{runner}/results/{label}/verdict.json"]
          and lint_inv["argv"] == ["python3","-I","tools/lint.py",path,"data/catalog.json"]
          and lint_inv["cwd"] == official["cwd"] == runner + "/checker"
          and lint_inv["exit_code"] == official["exit_code"] == entry["official_check_exit"] == entry["lint_exit"] == 0
          and not lint_inv["timed_out"] and not official["timed_out"], "wrong invocation or process status")
    check(sha(output / "canonical-check.sh") == sha(PRIOR / "canonical-check.sh")
          and read(unit / "checker-policy.json") == {"OMA_variables":{"OMA_FC":f"{runner}/formal-{label}"},
          "outer_process_watchdog_seconds":3150,"canonical_check_sh_sha256":sha(output / "canonical-check.sh")},
          "different checker bytes or resource policy")
    phase = read(output / "phase.json")
    sources = [r for k in ["accepted_prerequisites","reductions","proofs"] for r in req[k]]
    check(phase["canonical"] == req["checker_commit"] and phase["submission"] == req["clean_head"]
          and phase["submission_tree"] == req["clean_tree"] and phase["one_file_tree"] == row["check_tree"]
          and phase["phase_tree"] == req["proof_base_tree"] and phase["canonical_tree"] == req["base_tree"]
          and phase["phase_changes"] == sorted("A\t"+r["path"] for r in req["accepted_prerequisites"]+req["reductions"])
          and sorted(phase["changes"]) == sorted("A\t"+r["path"] for r in sources), "phase/base or tree changed")
    inputs = read(output / "canonical-inputs-before.json")
    check(inputs == read(output / "canonical-inputs-after.json")
          and all(i in inputs for i in req["canonical_inputs"]), "canonical input inventory changed")
    runtime = read(output / "runtime-before.json")
    check(runtime == read(output / "runtime-after.json") == read(unit / "runtime-after.json")
          and runtime["packages"] == req["runtime"]["packages"] and runtime["formal_commit"] == req["formal_commit"]
          and req["runtime"]["lean_compiler_commit"] in read(output / "compiler.json")["version"], "runtime differs")
    # Bind the exact eight overlay sources. The six stage-two reductions additionally
    # carry successful, raw, SHA-bound receipts on this same gated workflow run.
    phase_rows = req["accepted_prerequisites"] + req["reductions"]
    for r in phase_rows:
        check(sha(output / "phase-reductions" / Path(r["path"]).name) == r["sha256"], "overlay differs")
        check(any(v["path"] == r["path"] and v["git_blob"] == r["git_blob"]
                  and v["sha256"] == r["sha256"] for v in inputs), "unbound overlay source")
    for r in req["reductions"]:
        g = next(x for x in GATE["receipts"] if x["seq"] == r["original_receipt"])
        d = DEST / str(g["seq"])
        check(g["source_sha256"] == r["sha256"] and g["git_blob"] == r["git_blob"]
              and g["official_verdict"] == "accepted" and g["exit_code"] == 0 and g["axioms"] == ["propext"]
              and sha(d / "artifact" / str(g["seq"]) / "verdict.json") == g["verdict_sha256"]
              and sha(d / "artifact.zip") == g["archive_sha256"], "six-job dependency receipt differs")
    check(read(output / "compiler.json")["sha256"] == "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550", "compiler binary differs")
    check(runtime["lake_manifest_sha256"] == req["runtime"]["lake_manifest_sha256"], "runtime manifest differs")
    bindings = read(output / "accepted-prerequisites.json")
    check(len(bindings) == 2, "wrong prerequisite inventory")
    for r, bound in zip(req["accepted_prerequisites"], bindings):
        prior = PRIOR / {11236:"h3",11249:"h4"}[r["original_receipt"]]
        v = read(prior / "verdict.json")
        check(bound["seq"] == r["original_receipt"] and bound["git_blob"] == r["git_blob"]
              and bound["source_sha256"] == sha(prior / "source.lean") == r["sha256"]
              and bound["raw_verdict_sha256"] == sha(prior / "verdict.json") == r["accepted_source_verdict"]["verdict_sha256"]
              and sha(output / "phase-reductions" / Path(r["path"]).name) == r["sha256"]
              and HELP["audit_nonce"](v["log"],v["theorem"])[0] == bound["audit_nonce"], "prior binding differs")
    result = {"run":RUN, "attempt":1, "request_commit":HEAD, "request_sha256":PINS["request_sha256"],
              "seq":seq, "job":MATRIX[seq], "artifact":artifact["id"], "archive_sha256":sha(archive),
              "verified_members":len(inventory), "source_sha256":row["sha256"], "git_blob":blob,
              "target":expected["target"], "theorem":expected["theorem"], "official_verdict":"accepted",
              "verdict_sha256":sha(unit / "verdict.json"),"axioms":axioms,"audit_nonce":nonce,
              "elapsed_seconds":official["elapsed_seconds"],"exit_code":0,"check_tree":phase["one_file_tree"],
              "parent_gate_sha256":sha(DEST / "independent-reduction-gate.json"), "verified_phase_reductions":8}
    (local / "audited-receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(label, result["archive_sha256"], result["verdict_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sequence", type=int, choices=MATRIX, nargs="+")
    for seq in parser.parse_args().sequence:
        audit(seq)
