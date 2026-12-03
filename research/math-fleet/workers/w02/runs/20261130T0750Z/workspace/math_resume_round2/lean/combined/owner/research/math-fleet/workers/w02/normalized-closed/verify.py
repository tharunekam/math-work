"""Check the eight structural graph lemmas against immutable owner proof and reduction bytes."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from datetime import datetime, timezone

ROOT = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
OUT = ROOT / "evidence"
FC = ROOT / "fc"
OWNER = "tharunekam/open-math-agents"
W02 = "refs/heads/research/math-fleet/w02"
FROZEN_VERIFIER = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
ACCEPTED_HEAD = "74b5efb5646f9b8835085af94ec7289d431e16b0"
PARENT_HEAD = "e191f84ed55c2358d609a1160837cbc1397e06bd"
ACCEPTED_PATH = "proofs/Erdos1013.erdos_1013.parts.ii.R2.H1.lean"
PARENT_PATH = "reductions/Erdos1013.erdos_1013.parts.ii.R2.lean"
RESEARCH = "research/math-fleet/workers/w02/normalized-closed"
WORKFLOW = ".github/workflows/math-fleet-w02-normalized-closed.yml"
MODULE = "FleetResearchReplay.AcceptedBounds"
REVIEW_HASHES = {
    "Erdos1013NormalizedClosed.lean": "a816b019104bd8b843708fe0627641440c1cbe696abec32d8d660cd7e864a663",
    "IndependentGuards.lean": "c961e4ad309086e31abb3fdfcd581d78a98904e2adfdff1ca3da3181ad0aed6d",
    "AcceptedBounds.append.lean": "419731a87f71252f635b1cd27e80fe3d4df570c55e49d97ec0ecb3e03196573e",
}
REPLAY_HASHES = {
    "ReducedParent.lean": "5668fb652e7ddaa6f699bd64ab759d12019a032a5f566cd1ec5d8b2defa9adf0",
    "AcceptedBounds.lean": "1d6c4890d5a499dd99c20f3d369f9dd5eb12aad0d0105b9d1fcc51e7a7dc8f88",
    "GuardedHelper.lean": "7235828350cdc423c52b2f032b33f1b36b86188832de6769955616c45b8ac565",
}
THEOREMS = (
    "h3_le_card_of_le_chromaticNumber",
    "independent_delete_lower",
    "h3_independent_set_bound",
    "h3_normalized_step",
    "closed_neighborhood_delete_lower",
    "h3_closed_neighborhood_bound",
    "proper_induced_colorable",
    "h3_normalized_step_add",
)


REPORT_NAMES = tuple(
    f"{namespace}.{name}"
    for namespace in ("Erdos1013Normalized", "Erdos1013NormalizedAudit")
    for name in THEOREMS
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_replay_files():
    for name, digest in REPLAY_HASHES.items():
        require(sha((OUT / name).read_bytes()) == digest, "unexpected replay input: " + name)


def write_json(name, value):
    OUT.mkdir(exist_ok=True)
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def trusted_adapter():
    control = ROOT / "control"
    path = control / "research/math-fleet/verifier/verify.py"
    require(sha(path.read_bytes()) == "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c",
            "frozen adapter bytes differ")
    spec = importlib.util.spec_from_file_location("frozen_verifier", path)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    verifier.head(control, FROZEN_VERIFIER)
    return verifier


def read_blob(verifier, repo, path, expected=None):
    entry = verifier.git(repo, "ls-tree", "HEAD", "--", path).stdout.decode().strip().split(None, 3)
    require(len(entry) == 4 and entry[:2] == ["100644", "blob"] and entry[3] == path, "unexpected file: " + path)
    blob = verifier.git(repo, "show", "HEAD:" + path).stdout
    require(entry[2] == verifier.blob_id(blob) and blob == (repo / path).read_bytes(), "checkout bytes differ: " + path)
    if expected:
        require(entry[2] == expected, "unexpected Git blob: " + path)
    return blob, entry[2]


def prepare():
    v = trusted_adapter()
    require(os.environ["GITHUB_REPOSITORY"] == OWNER and os.environ["GITHUB_REF"] == W02 and
            os.environ["GITHUB_EVENT_NAME"] == "push", "unexpected execution context")
    source, accepted, parent = (ROOT / p for p in ("source", "accepted", "parent"))
    v.head(source, os.environ["GITHUB_SHA"])
    v.head(accepted, ACCEPTED_HEAD)
    v.head(parent, PARENT_HEAD)
    v.check_fc_pins()
    proof, proof_blob = read_blob(v, accepted, ACCEPTED_PATH, "37eb99e44530cb498595f9499bad56b0913eef81")
    require(sha(proof) == "c0262de13ca69107971524225a685e22ae26ee4e72c307e6767b8fb458acb5a3", "accepted proof mismatch")
    red, red_blob = read_blob(v, parent, PARENT_PATH, "e7be8de4faaf2eb62839ea36be8fc5ea1207e753")
    OUT.mkdir(exist_ok=True)
    (OUT / "ReducedParent.lean").write_bytes(red)
    (OUT / "AcceptedProof.lean").write_bytes(proof)
    files = {}
    for name, expected in REVIEW_HASHES.items():
        data, git_blob = read_blob(v, source, RESEARCH + "/" + name)
        require(sha(data) == expected, "unreviewed input bytes: " + name)
        (OUT / name).write_bytes(data)
        files[name] = {"git_blob": git_blob, "sha256": expected}
    accepted_module = proof + (OUT / "AcceptedBounds.append.lean").read_bytes()
    guarded = (OUT / "Erdos1013NormalizedClosed.lean").read_bytes() + b"\n" + (OUT / "IndependentGuards.lean").read_bytes()
    (OUT / "AcceptedBounds.lean").write_bytes(accepted_module)
    (OUT / "GuardedHelper.lean").write_bytes(guarded)
    verify_replay_files()
    write_json("provenance.json", {
        "owner": OWNER, "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "proof_dependency_commit": ACCEPTED_HEAD,
        "proof_dependency_blob": proof_blob, "proof_dependency_sha256": sha(proof),
        "parent_reduction_commit": PARENT_HEAD, "parent_reduction_blob": red_blob,
        "frozen_adapter_commit": FROZEN_VERIFIER, "source_files": files, "guarded_sha256": sha(guarded),
        "accepted_module_sha256": sha(accepted_module), "workflow_sha256": sha((source / WORKFLOW).read_bytes()),
        "driver_sha256": sha((source / RESEARCH / "verify.py").read_bytes()),
    })


def run_lean(name, args):
    lake = Path(os.environ["ELAN_HOME"]) / "bin/lake"
    cmd = [str(lake), *args]
    start = datetime.now(timezone.utc).isoformat()
    with (OUT / (name + ".log")).open("wb") as log:
        result = subprocess.run(cmd, cwd=FC, stdout=log, stderr=subprocess.STDOUT, timeout=1200)
    write_json(name + ".json", {"argv": cmd, "exit_code": result.returncode, "started_at": start,
                               "finished_at": datetime.now(timezone.utc).isoformat()})
    require(result.returncode == 0, name + " failed, see " + name + ".log")


def checked_reports(verifier, log):
    require("sorryAx" not in log, "forbidden axiom in kernel log")
    reports = {}
    for theorem in REPORT_NAMES:
        axioms, printed = verifier.axioms_from_log(log, theorem)
        reports[theorem] = {"axioms": axioms, "actual_report": printed}
    return reports


def gate():
    verify_replay_files()
    result = json.loads((OUT / "result.json").read_bytes())
    provenance = json.loads((OUT / "provenance.json").read_bytes())
    require(result.get("accepted") is True and result.get("scope") == "research_helper"
            and result.get("claims_catalog_closure") is False, "research check did not pass")
    for key, env_key in (("source_commit", "GITHUB_SHA"), ("run_id", "GITHUB_RUN_ID"),
                         ("run_attempt", "GITHUB_RUN_ATTEMPT")):
        require(result.get(key) == provenance.get(key) == os.environ[env_key],
                "result/provenance execution identity mismatch: " + key)
    for phase, key in (("dependency-build", "dependency_exit_code"), ("kernel", "kernel_exit_code")):
        invocation = json.loads((OUT / (phase + ".json")).read_bytes())
        require(invocation["exit_code"] == 0 and result[key] == 0, phase + " did not succeed")
    require(result.get("guarded_sha256") == sha((OUT / "GuardedHelper.lean").read_bytes()),
            "result refers to different guarded source bytes")
    actual = checked_reports(trusted_adapter(), (OUT / "kernel.log").read_text())
    require(result.get("reports") == actual, "result differs from the sixteen checked axiom reports")


def check():
    verify_replay_files()
    v = trusted_adapter()
    provenance = json.loads((OUT / "provenance.json").read_bytes())
    require(sha((OUT / "GuardedHelper.lean").read_bytes()) == provenance["guarded_sha256"], "guarded source changed")
    require(sha((OUT / "AcceptedBounds.lean").read_bytes()) == provenance["accepted_module_sha256"], "dependency changed")
    for directory, name, source in (("OMAReductions", "R_Erdos1013_erdos_1013_parts_ii_R2", "ReducedParent.lean"),
                                    ("FleetResearchReplay", "AcceptedBounds", "AcceptedBounds.lean")):
        (FC / directory).mkdir(exist_ok=True)
        with (FC / directory / (name + ".lean")).open("xb") as destination:
            destination.write((OUT / source).read_bytes())
        with (FC / "lakefile.toml").open("a") as lakefile:
            lakefile.write(f'\n[[lean_lib]]\nname = "{directory}"\nglobs = ["{directory}.+"]\n')
    run_lean("dependency-build", ["build", MODULE])
    run_lean("kernel", ["env", "lean", str(OUT / "GuardedHelper.lean")])
    log = (OUT / "kernel.log").read_text()
    reports = checked_reports(v, log)
    require(sha((OUT / "GuardedHelper.lean").read_bytes()) == provenance["guarded_sha256"], "source changed during check")
    require(sha((FC / "FleetResearchReplay/AcceptedBounds.lean").read_bytes()) == provenance["accepted_module_sha256"],
            "dependency changed during build")
    write_json("result.json", {"scope":"research_helper", "accepted":True, "claims_catalog_closure":False,
                               "source_commit":provenance["source_commit"], "run_id":provenance["run_id"],
                               "run_attempt":provenance["run_attempt"], "guarded_sha256":provenance["guarded_sha256"],
                               "dependency_exit_code":0, "kernel_exit_code":0, "reports":reports})


def report():
    for name in ("provenance.json","environment.json","dependency-build.json","kernel.json",
                 "dependency-build.log","kernel.log","result.json"):
        path = OUT / name
        if path.is_file():
            data = path.read_bytes()
            print(f"=== {name} sha256={sha(data)} ===")
            for line in data[-9000:].decode(errors="replace").splitlines():
                print("    " + line)
    lines = [f"{sha(p.read_bytes())}  {p.name}" for p in sorted(OUT.glob("*")) if p.is_file() and p.name != "SHA256SUMS"]
    (OUT / "SHA256SUMS").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    phase = sys.argv[1]
    try:
        if phase == "environment":
            trusted_adapter().environment()
        elif phase == "prepare":
            prepare()
        elif phase == "check":
            check()
        elif phase == "report":
            report()
        elif phase == "gate":
            gate()
        else:
            raise ValueError("unknown phase")
    except Exception as exc:
        if phase != "gate":
            write_json("result.json", {"scope":"research_helper", "accepted":False, "phase":phase, "error":str(exc)})
        print(f"{phase}: {exc}", file=sys.stderr)
        sys.exit(1)
