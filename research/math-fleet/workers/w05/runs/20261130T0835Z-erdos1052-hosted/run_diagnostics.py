"""Check frozen H2 proof components on a separate hosted Lean process.

This is diagnostic evidence for an exact copied statement. It does not run the
official checker, publish a proof, or certify a catalog or leaderboard result.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

REPOSITORY = "tharunekam/open-math-agents"
BRANCH = "refs/heads/research/math-fleet/w05"
PREFIX = "research/math-fleet/workers/w05/runs/20261130T0835Z-erdos1052-hosted"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDITS = ["chargeFastLog2_eq", "checkFoldedGroups_sound", "scanChildren_sound",
          "checkLocalNat_to_pruned", "replayChargeListForced_sound",
          "lookupChargeAnchor_entry", "lookupChargeAnchor_sound",
          "replayChargeListContinuation_sound", "replayCachedChargeStep_direct",
          "replayWithCache_empty", "replayWithCache_sound", "targetOfSupported"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], timeout=30).decode().strip()


def tracked(repo, rel, expected=None):
    path = repo / rel
    assert path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(repo)
    data = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert git(repo, "rev-parse", "HEAD:" + rel) == blob, "Changed tracked input: " + rel
    result = {"bytes": len(data), "sha256": digest(data), "git_blob": blob}
    if expected is not None:
        assert result == expected, "Frozen source mismatch: " + rel
    return data, result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--fc", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    repo, fc, out = (p.resolve() for p in (args.repo, args.fc, args.out))
    out.mkdir(parents=True, exist_ok=False)
    receipt = {"format": "erdos1052-hosted-diagnostic-v1", "repository": REPOSITORY,
               "workflow_head": os.environ.get("GITHUB_SHA"),
               "run_id": os.environ.get("GITHUB_RUN_ID"), "steps": [],
               "official_checker_attempted": False, "catalog_accepted": False,
               "publication_or_credit": False, "full_fixture_kernel_passed": False}
    def save():
        (out / "RESULT.json").write_text(json.dumps(receipt, indent=2) + "\n")
    try:
        assert os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
        assert os.environ.get("GITHUB_REF") == BRANCH
        assert git(repo, "rev-parse", "HEAD") == receipt["workflow_head"]
        assert Path(__file__).resolve() == repo / PREFIX / "run_diagnostics.py"
        manifest_bytes, manifest_identity = tracked(repo, PREFIX + "/INPUTS.json")
        manifest = json.loads(manifest_bytes)
        assert manifest["repository"] == REPOSITORY
        assert manifest["formal_conjectures"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        assert manifest["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
        assert git(fc, "rev-parse", "HEAD") == manifest["formal_conjectures"]
        assert git(fc / ".lake/packages/mathlib", "rev-parse", "HEAD") == manifest["mathlib"]
        identities = {}
        for rel, expected in manifest["files"].items():
            _, identities[rel] = tracked(repo, rel, expected)
        receipt.update(manifest=manifest_identity, source_inputs=identities)
        version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=fc,
                                          timeout=60, text=True)
        assert "version 4.33.1," in version
        assert "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
        (out / "lean-version.txt").write_text(version)
        receipt["system"] = {"cpu_count": os.cpu_count(), "meminfo": Path("/proc/meminfo").read_text()}
        fixture = (repo / PREFIX / "HierarchicalFixture.lean").read_text()
        marker = "private def checkedChargeAnchor "
        assert fixture.count(marker) == 1
        prefix = fixture.split(marker, 1)[0]
        audits = "\n".join("#print axioms " + n for n in AUDITS)
        generic = prefix + audits + "\nend Erdos1052ChargeCertificate\n"
        calibration = prefix + """set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem calibration544 :
    replayChargeListForced 40 3967 140737488355328 [43,67,103,127,157,3967] 724 = some 27659 := by
  decide +kernel
private theorem calibration544_supported :
    Supported 40 3967 140737488355328 ([43,67,103,127,157,3967] : List Nat).toFinset :=
  replayChargeListForced_sound 40 3967 140737488355328 [43,67,103,127,157,3967] 724 27659 calibration544
#print axioms calibration544_supported
end Erdos1052ChargeCertificate
"""
        stages = [("generic", generic, 1, 300, AUDITS),
                  ("calibration544", calibration, 1, 300, ["calibration544_supported"]),
                  ("full_fixture", fixture, 2, 1800, ["OMA.solution"])]
        save()
        for name, source, threads, seconds, expected_names in stages:
            path = out / (name + ".lean")
            path.write_text(source)
            entry = {"name": name, "source_sha256": digest(path.read_bytes()),
                     "source_bytes": path.stat().st_size, "lean_num_threads": threads,
                     "timeout_seconds": seconds, "status": "running"}
            receipt["steps"].append(entry)
            save()
            command = ["timeout", "--kill-after=10s", str(seconds), "lake", "env", "lean", f"-j{threads}",
                       "-DmaxHeartbeats=2000000", "-DmaxRecDepth=100000",
                       "-Dprofiler=true", "-Dprofiler.threshold=500", str(path)]
            env = {**os.environ, "LEAN_NUM_THREADS": str(threads)}
            start = time.monotonic()
            with (out / (name + ".log")).open("w") as log:
                run = subprocess.run(command, cwd=fc, env=env, stdout=log, stderr=subprocess.STDOUT)
            logtext = (out / (name + ".log")).read_text()
            entry.update(command=command, exit_code=run.returncode,
                         elapsed_seconds=round(time.monotonic() - start, 3),
                         cumulative_child_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                         log_sha256=digest(logtext.encode()), status="finished")
            save()
            print(json.dumps(entry), flush=True)
            print(logtext, flush=True)
            assert run.returncode == 0, "Lean stage failed: " + name
            assert "sorryAx" not in logtext
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", logtext)
            empty = re.findall(r"'([^']+)' does not depend on any axioms", logtext)
            names = [n for n, _ in reports] + empty
            for expected in expected_names:
                assert sum(n == expected or n.endswith("." + expected) for n in names) == 1, "Missing named axiom audit: " + expected
            for _, axioms in reports:
                assert {a.strip() for a in axioms.split(",") if a.strip()} <= ALLOWED
            entry["named_axiom_audits_passed"] = True
            entry["status"] = "kernel_passed"
            save()
        receipt["full_fixture_kernel_passed"] = True
    except BaseException as exc:
        receipt["error"] = str(exc)
        raise
    finally:
        save()


if __name__ == "__main__":
    main()
