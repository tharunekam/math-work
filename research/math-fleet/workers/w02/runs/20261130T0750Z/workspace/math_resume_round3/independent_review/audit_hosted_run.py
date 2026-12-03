"""Replay the static portions of the unmodified owner verifier against its hosted evidence."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
sys.path.insert(0, str(ROUND / "integration"))
import make_request as integration

owner = integration.owner
read = owner.read_json
digest = owner.digest
initial = ROUND / "verification/initial"
evidence = initial / "evidence"
helper = evidence / "color-cover"
api = read(HERE / "HOSTED_API.json")
source_commit = "e1d585000ec33e74361d9ae5f2bd62faabd5baea"
request_commit = "8627850e5c7257a87c354d81b166db699a57ccf0"
archive_sha = "f498621bca5acf77ebaebc6826fb264b91ac22e2f0856f3adbd704c8e2a15b37"
assert api["repository"] == owner.REPOSITORY
run, job, artifact = api["run"], api["job"], api["artifact"]
assert run["id"] == job["run_id"] == artifact["workflow_run"]["id"] == 46377223843
assert run["head_sha"] == artifact["workflow_run"]["head_sha"] == request_commit
assert run["attempt"] == 1 and run["event"] == "push" and run["head_branch"] == "research/math-fleet/w02"
assert run["status"] == job["status"] == "completed" and run["conclusion"] == job["conclusion"] == "success"
assert job["id"] == 141707486857 and artifact["id"] == 15356753517
assert all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"])
assert api["request_commit_parent"] == source_commit
zip_path = initial / "evidence.zip"
assert digest(zip_path.read_bytes()) == archive_sha == artifact["digest"].removeprefix("sha256:")
assert zip_path.stat().st_size == artifact["size_in_bytes"] == 40884

on_disk = {str(p.relative_to(evidence)) for p in evidence.rglob("*") if p.is_file()}
with ZipFile(zip_path) as archive:
    assert archive.testzip() is None and len(archive.namelist()) == len(on_disk)
    assert set(archive.namelist()) == on_disk
    for name in sorted(on_disk):
        assert archive.read(name) == (evidence / name).read_bytes()
manifest = {}
for line in (evidence / "SHA256SUMS").read_text().splitlines():
    sha, name = line.split("  ", 1)
    assert name not in manifest and re.fullmatch("[a-f0-9]{64}", sha)
    assert digest((evidence / name).read_bytes()) == sha
    manifest[name] = sha
assert set(manifest) == on_disk - {"SHA256SUMS"}

raw_request = (evidence / "request.json").read_bytes()
assert raw_request == (initial / "request.json").read_bytes()
assert owner.blob_id(raw_request) == "1dae197d4a68b977b506ef273a033ab84dd98718"
request = owner.validate_request(raw_request)
assert len(request["helpers"]) == 1
item = request["helpers"][0]
assert item["source"]["commit"] == item["guard"]["commit"] == source_commit
candidate = ROUND / "finite_cover/assembled"
source, guard = (helper / "source.lean").read_bytes(), (helper / "guard.lean").read_bytes()
assert source == (candidate / "ColorCoverRecurrence.lean").read_bytes()
assert guard == (candidate / "RecurrenceGuards.lean").read_bytes()
assert integration.checked_declarations(source, guard) == item["declarations"]
assert read(ROUND / "integration/INTEGRATION_CHECKS.json")["declarations_match_preflight_in_order"]
expected, directives = owner.assembled_bytes(item, source, guard)
assert (helper / "assembled.lean").read_bytes() == expected and (helper / "audit.lean").read_bytes() == directives
assert digest(expected) == integration.ASSEMBLED_SHA256
validation, provenance = read(evidence / "validation.json"), read(evidence / "provenance.json")
owner.verify_provenance(raw_request, validation, provenance, [owner.input_entry(item, expected)])
assert validation["run_id"] == str(run["id"]) and validation["run_attempt"] == "1"
assert validation["workflow_commit"] == run["head_sha"] and validation["status"] == "validated"
assert validation["changed_paths"] == [owner.REQUEST_PATH]
workflow = (HERE / "hosted_workflow.yml").read_bytes()
assert owner.blob_id(workflow) == api["workflow_blob"] and digest(workflow) == provenance["workflow_sha256"]
assert digest((ROUND / "integration/owner_verifier.py").read_bytes()) == provenance["adapter_sha256"] == integration.DRIVER_SHA256
env = read(evidence / "environment.json")
assert (evidence / "environment.json").read_bytes() == (evidence / "environment-after.json").read_bytes()
assert env["pins"] == provenance["pins"] == owner.PINS
assert owner.PINS["lean_commit"] in env["versions"]["lean"] and "version 4.33.1," in env["versions"]["lean"]
assert env["packages"]["mathlib"] == owner.PINS["mathlib_commit"]
baseline = ROUND.parent / "math_resume_round2/review/color_cover_46364122039/environment.json"
assert env == read(baseline)

names = [pair[key] for pair in item["declarations"] for key in ("name", "guard_name")]
log = (helper / "compile.log").read_text()
reports = owner.parse_axioms(log, names)
assert len(reports) == len(set(names)) == len(directives.splitlines()) == 44
assert list(reports) == names
assert reports == read(helper / "axioms.json")
assert all(set(d["axioms"]) <= owner.ALLOWED_AXIOMS for d in reports.values())
result = read(evidence / "result.json")
assert result["status"] == "kernel_checked" and result["purpose"] == "kernel_helper"
assert all(result[k] is False for k in ("official_checked", "catalog_acceptance", "new_mathematical_result_claimed"))
assert result["run_id"] == str(run["id"]) and result["run_attempt"] == "1"
assert result["workflow_commit"] == request_commit and result["verification_key"] == owner.verification_key(request)
assert len(result["helpers"]) == 1 and result["helpers"][0]["axioms"] == reports

# Preserve the logged host pathname for argv comparison. Direct every byte read and derived JSON
# write to the scratch copy. No running compiler or live dependency tree is substituted.
class ArchiveFile:
    def __init__(self, local, hosted):
        self.local, self.hosted = local, hosted

    def __truediv__(self, name):
        return ArchiveFile(self.local / name, self.hosted / name)

    def __str__(self):
        return str(self.hosted)

    def __fspath__(self):
        return str(self.local)

    def read_bytes(self):
        return self.local.read_bytes()

    def read_text(self, **options):
        return self.local.read_text(**options)


host = Path("/home/runner/work/open-math-agents/open-math-agents")
os.environ["ELAN_HOME"] = str(host / ".elan")
owner.FC = host / "fc"
invocation = read(helper / "invocation.json")
assert invocation["exit_code"] == 0 and invocation["timed_out"] is False
with tempfile.TemporaryDirectory(dir=HERE) as temp:
    local_copy = Path(temp) / "color-cover"
    shutil.copytree(helper, local_copy)
    local_helper = ArchiveFile(local_copy, host / "helper-evidence" / "color-cover")
    outcome = owner.assess_helper(item, local_helper)
    assert outcome == result["helpers"][0] and read(local_copy / "axioms.json") == reports
owner.OUT = evidence
sys.argv = [str(ROUND / "integration/owner_verifier.py"), "gate"]
assert owner.main() == 0

frequency = Counter(", ".join(report["axioms"]) for report in reports.values())
summary = {
    "verdict": "independently_confirmed_hosted_kernel_checked",
    "repository": owner.REPOSITORY, "source_commit": source_commit, "request_commit": request_commit,
    "run": run, "job_id": job["id"], "job_steps_all_success": True, "artifact_id": artifact["id"],
    "zip_sha256": archive_sha, "zip_bytes": zip_path.stat().st_size, "zip_members": len(on_disk),
    "sha256sums_members_checked": len(manifest), "all_extracted_bytes_match_zip": True,
    "validation": validation, "compiled_source_sha256": digest(source), "compiled_guard_sha256": digest(guard),
    "compiled_assembled_sha256": digest(expected), "compiled_assembled_bytes": len(expected),
    "unchanged_verifier_sha256": integration.DRIVER_SHA256, "workflow_sha256": digest(workflow),
    "axiom_reports_in_compiler_log": len(reports), "pair_count": len(item["declarations"]),
    "axiom_families_and_frequencies": dict(frequency), "reports_match_exact_order": True,
    "final_recurrence_and_guard_reports": {n: reports[n] for n in names[-2:]},
    "environment_before_and_after_identical": True, "environment_equals_previous_pinned_run": True,
    "environment_sha256": manifest["environment.json"], "environment": env, "hosted_invocation": invocation,
    "owner_static_checks_replayed": ["validate_request", "assembled_bytes", "verify_provenance", "parse_axioms",
                                     "assess_helper", "gate"],
    "owner_assess_helper_result_equals_archived": True, "owner_gate_exit_code": 0,
    "local_lean_execution": False, "catalog_acceptance": False, "official_checked": False,
    "asymptotic_ratio_claim": False,
}
(HERE / "HOSTED_KERNEL_AUDIT.json").write_text(json.dumps(summary, indent=2) + "\n")
print(f"{summary['verdict']}: {len(names)} actual reports, {dict(frequency)}; {len(manifest)} checksums")
