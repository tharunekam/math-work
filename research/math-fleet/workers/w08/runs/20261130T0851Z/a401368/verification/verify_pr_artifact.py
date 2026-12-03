#!/usr/bin/env python3
"""Read-only audit of an actual two-file check-proof PR verdict artifact."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import stat
import zipfile

OWNER = "tharunekam/open-math-agents"
TARGETS = {
    "oeis-a352632.R1.H1": ("OMA.R_oeis_a352632_R1.H1", "OMAReductions.R_oeis_a352632_R1", "reductions/oeis-a352632.R1.lean"),
    "oeis-a343411.R1.H1": ("OMA.R_oeis_a343411_R1.H1", "OMAReductions.R_oeis_a343411_R1", "reductions/oeis-a343411.R1.lean"),
    "oeis-a267861.R1.H1": ("OMA.R_oeis_a267861_R1.H1", "OMAReductions.R_oeis_a267861_R1", "reductions/oeis-a267861.R1.lean"),
    "oeis-a275656.R1.H1": ("OMA.R_oeis_a275656_R1.H1", "OMAReductions.R_oeis_a275656_R1", "reductions/oeis-a275656.R1.lean"),
    "oeis-a401368.R1.H1": ("OMA.R_oeis_a401368_R1.H1", "OMAReductions.R_oeis_a401368_R1", "reductions/oeis-a401368.R1.lean"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def unique(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "duplicate JSON key: " + key)
        out[key] = value
    return out


def js(data):
    return json.loads(data, object_pairs_hook=unique)


def positive(value, label):
    need(type(value) is int and value > 0, "invalid " + label)


def successful(obj, label):
    need(obj["status"] == "completed" and obj["conclusion"] == "success", label + " was not actually successful")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for flag in ("expected", "zip", "proof", "job-log"):
        ap.add_argument("--" + flag, required=True, type=Path)
    args = ap.parse_args()
    expected_raw = args.expected.read_bytes()
    e = js(expected_raw)
    target = e["target_id"]
    need(target in TARGETS, "target outside the target allowlist")
    lean_target, module, reduction = TARGETS[target]
    for key, count in (("source_commit_S", 40), ("proof_sha256", 64), ("proof_git_blob", 40)):
        need(isinstance(e.get(key), str) and re.fullmatch(r"[0-9a-f]{" + str(count) + "}", e[key]), "invalid " + key)
    S = e["source_commit_S"]
    proof = args.proof.read_bytes()
    need(sha(proof) == e["proof_sha256"] and blob(proof) == e["proof_git_blob"], "frozen proof bytes mismatch")
    pr, run, job, artifact, merge = (e[k] for k in ("actual_pr", "actual_run", "actual_job", "actual_artifact", "synthetic_merge"))
    for obj, fields in ((pr, ("number",)), (run, ("id", "run_attempt")), (job, ("id", "run_id", "run_attempt")), (artifact, ("id", "size_in_bytes"))):
        need(isinstance(obj, dict), "authenticated metadata is required")
        for field in fields:
            positive(obj.get(field), field)
    need(run["run_attempt"] == job["run_attempt"] == 1,
         "this narrow auditor supports first attempts only; reruns require a separate audit")
    number = pr["number"]
    need(pr["html_url"] == f"https://github.com/{OWNER}/pull/{number}" and
         pr["base"]["repo"]["full_name"] == pr["head"]["repo"]["full_name"] == OWNER and
         pr["base"]["ref"] == "main" and pr["head"]["sha"] == S, "PR repository/base/exact head mismatch")
    successful(run, "check-proof run")
    need(run["name"] == f"check-proof #{number}" and run["path"] == ".github/workflows/check-proof.yml" and
         run["event"] == "pull_request" and run["head_sha"] == S and
         run["repository"]["full_name"] == OWNER and
         run["html_url"] == f"https://github.com/{OWNER}/actions/runs/{run['id']}", "wrong actual PR run")
    successful(job, "check-proof job")
    need(job["name"] == "check" and job["run_id"] == run["id"] and
         job["run_attempt"] == run["run_attempt"], "job/run/attempt mismatch")
    M = merge["sha"]
    need(isinstance(M, str) and re.fullmatch(r"[0-9a-f]{40}", M) and M != S,
         "invalid synthetic merge commit")
    parents = merge["parents"]
    need(isinstance(parents, list) and len(parents) == 2 and
         all(isinstance(p, dict) and isinstance(p.get("sha"), str) and re.fullmatch(r"[0-9a-f]{40}", p["sha"]) for p in parents) and
         parents[1]["sha"] == S and parents[0]["sha"] != S,
         "synthetic merge must have exact source S as its second parent")
    need(merge["url"] in (f"https://api.github.com/repos/{OWNER}/git/commits/{M}",
                          f"https://api.github.com/repos/{OWNER}/commits/{M}"),
         "synthetic merge repository/commit mismatch")
    run_prs = [p for p in run["pull_requests"] if p.get("number") == number]
    need(len(run_prs) == 1 and run_prs[0]["head"]["sha"] == S and
         run_prs[0]["base"]["sha"] == parents[0]["sha"],
         "tested synthetic merge does not match the actual run's PR source/base")
    retrieval = e["job_log_retrieval"]
    need(retrieval["repository"] == OWNER and retrieval["job_id"] == job["id"] and
         retrieval["run_id"] == run["id"] and retrieval["run_attempt"] == 1 and
         retrieval["source"] == "github_fetch_workflow_job_logs decoded content" and
         retrieval["api_url"] == f"https://api.github.com/repos/{OWNER}/actions/jobs/{job['id']}/logs",
         "authenticated job-log retrieval is not bound to this actual job/run/attempt")
    positive(retrieval["decoded_utf8_bytes"], "decoded job-log byte count")
    need(isinstance(retrieval["decoded_utf8_sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", retrieval["decoded_utf8_sha256"]),
         "authenticated decoded job-log hash is required")
    log_raw = args.job_log.read_bytes()
    need(len(log_raw) == retrieval["decoded_utf8_bytes"] and
         sha(log_raw) == retrieval["decoded_utf8_sha256"], "actual job-log bytes mismatch")
    lines = log_raw.decode("utf-8").splitlines()
    stamp = r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\.[0-9]{7}Z "
    def command_positions(command):
        return [i for i, line in enumerate(lines)
                if re.fullmatch(stamp + re.escape("[command]/usr/bin/git " + command), line)]
    positions = command_positions("log -1 --format=%H")
    need(len(positions) == 1 and positions[0] + 1 < len(lines),
         "expected one actual checkout git-log command and immediate result")
    checkout_report = re.fullmatch(stamp + r"([0-9a-f]{40})", lines[positions[0] + 1])
    need(checkout_report is not None and checkout_report[1] == M,
         "actual checkout commit is not the authenticated tested merge")
    fetches = command_positions("-c protocol.version=2 fetch --no-tags --prune --no-recurse-submodules --filter=blob:none --depth=2 origin +" + M + f":refs/remotes/pull/{number}/merge")
    checkouts = command_positions(f"checkout --progress --force refs/remotes/pull/{number}/merge")
    need(len(fetches) == len(checkouts) == 1 and fetches[0] < checkouts[0] < positions[0],
         "actual merge fetch/checkout/log sequence is not bound to this PR")
    # GitHub surfaces may report the PR source or tested merge in this field.
    # Both allowed commits are independently bound above; no other SHA is accepted.
    need(job["head_sha"] in (S, M), "job head is neither verified source nor tested merge")
    steps = job["steps"]
    need(isinstance(steps, list), "actual job steps are required")
    for name in ("Compile and audit axioms", "Fail unless accepted"):
        matches = [s for s in steps if s.get("name") == name]
        need(len(matches) == 1, "missing or duplicated actual step: " + name)
        successful(matches[0], name)
    need(artifact["name"] == "verdict" and artifact["expired"] is False and
         artifact["workflow_run"]["id"] == run["id"] and
         artifact["workflow_run"]["head_sha"] == S, "verdict artifact/run binding mismatch")
    digest = artifact["digest"]
    need(isinstance(digest, str) and re.fullmatch(r"sha256:[0-9a-f]{64}", digest), "authenticated archive digest required")
    archive = args.zip.read_bytes()
    need(len(archive) == artifact["size_in_bytes"] and sha(archive) == digest[7:], "archive size/digest mismatch")
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        infos = z.infolist()
        need(len(infos) == 2 and {i.filename for i in infos} == {"pr.txt", "verdict.json"}, "archive must contain exactly pr.txt and verdict.json")
        for item in infos:
            mode = item.external_attr >> 16
            need(not item.is_dir() and not stat.S_ISLNK(mode) and stat.S_IFMT(mode) in (0, stat.S_IFREG), "nonregular artifact payload")
        need(z.testzip() is None, "ZIP CRC failure")
        pr_raw, verdict_raw = z.read("pr.txt"), z.read("verdict.json")
    need(pr_raw == f"{number}\n".encode(), "artifact PR number mismatch")
    verdict = js(verdict_raw)
    need(verdict["verdict"] == "accepted" and verdict["ok"] is True and verdict["errors"] == [] and
         verdict["file"] == f"proofs/{target}.lean" and verdict["problem"] == target and
         verdict["type"] == "step" and verdict["polarity"] == "proof" and
         verdict["theorem"] == "OMA.solution" and verdict["target"] == lean_target and
         verdict["imports"] == module and verdict["prerequisite"] == reduction and
         verdict["needsReduction"] == target.rsplit(".H", 1)[0] and not verdict.get("skipAxiomsOf"),
         "official verdict does not accept the exact intended proof target")
    log = verdict["log"]
    need(isinstance(log, str) and "sorryAx" not in log, "missing or disallowed actual axiom report")
    report = re.fullmatch(r"'OMA\.solution' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log.strip())
    need(report is not None, "expected one complete actual OMA.solution axiom report")
    axioms = sorted({a.strip() for a in (report[1] or "").split(",") if a.strip()})
    need(set(axioms) <= ALLOWED, "disallowed transitive axiom")
    print(json.dumps({
        "status": "PASS_ACTUAL_PR_CHECK_ARTIFACT", "repository": OWNER,
        "target_id": target, "pr_number": number, "proof_source_commit_S": S,
        "proof_sha256": sha(proof), "proof_git_blob": blob(proof),
        "run_id": run["id"], "run_attempt": run["run_attempt"], "job_id": job["id"],
        "synthetic_merge_commit": M, "synthetic_merge_parents": [p["sha"] for p in parents],
        "actual_compile_step": "success", "actual_final_acceptance_step": "success",
        "attempt_policy": "first_attempt_only", "job_log_sha256": sha(log_raw),
        "job_log_bytes": len(log_raw), "actual_checkout_merge": checkout_report[1],
        "checkout_report_line": positions[0] + 2,
        "artifact_id": artifact["id"], "artifact_sha256": sha(archive), "artifact_bytes": len(archive),
        "pr_txt_sha256": sha(pr_raw), "verdict_sha256": sha(verdict_raw),
        "actual_axioms": axioms, "official_verdict": "accepted",
        "expected_json_sha256": sha(expected_raw), "auditor_sha256": sha(Path(__file__).read_bytes()),
        "metadata_authentication": "Controller-supplied authenticated GitHub observations",
        "scope": "Exact proof-head PR check only; final merge and CONTROL acceptance are separate",
        "merge_status_reviewed": False, "parent_conjecture_closed": False,
        "remote_operation_performed": False, "fresh_lean_run_performed": False,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, zipfile.BadZipFile) as error:
        raise SystemExit("PR ARTIFACT AUDIT FAILED: " + str(error))
