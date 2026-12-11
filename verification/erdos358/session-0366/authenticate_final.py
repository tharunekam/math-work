#!/usr/bin/env python3
"""Offline authentication of the recorded complete hosted result; runs no Lean."""
import argparse
import hashlib
import json
import re
import subprocess
import zipfile
from pathlib import Path

BASE = "effe35af06ac2e01ac83f4a57ce2153e4d4f18fa"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
NAMES = {
    "PrimeBlockInjection": ["total", "blocks", "weight_le_endpoint", "endpoint_mem", "sum_div_le_card"],
    "PrimeBlockUpper": ["odd_prime_gap", "odd_prime_span", "block_weight_lower", "card_le_odd_prime_counting_sum", "card_le_prime_counting_sum"],
    "MoserLengthSandwich": ["lengthClass", "lengthPrimes", "prefix_min", "length_upper", "length_lower", "moser_finite_sandwich"],
    "MoserSublinearError": ["eventually_large_prime_index", "prefix_superquadratic", "maxLength", "maxLength_cap", "maxLength_prefix", "primeLengthSum", "block_le_primeLengthSum", "length_error_sublinear"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
WORK = "/home/runner/work/math-work/math-work"
WORKFLOW = ".github/workflows/e358-surrogate-0366.yml"


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--run", type=Path, required=True)
    args = parser.parse_args()
    repo, run = args.repo.resolve(), args.run.resolve()
    metadata = json.loads((run / "github-artifact.json").read_text())
    raw = (run / "artifact.zip").read_bytes()
    need(len(raw) == metadata["size_in_bytes"] and "sha256:" + sha(raw) == metadata["digest"], "GitHub archive digest")
    commit = metadata["workflow_run"]["head_sha"]
    need(metadata["workflow_run"]["head_branch"] == "swarm/problem-Erdos358.erdos_358", "branch")
    observed_run = json.loads((run / "github-run.json").read_text())
    observed_job = json.loads((run / "github-job.json").read_text())
    run_id = metadata["workflow_run"]["id"]
    need(observed_run["id"] == run_id and observed_run["head_sha"] == commit, "run source identity")
    need(observed_run["head_branch"] == metadata["workflow_run"]["head_branch"], "run branch")
    need(observed_run["path"] == WORKFLOW and observed_run["workflow_id"] == 450474175, "workflow identity")
    need(observed_run["event"] == "push" and observed_run["repository"]["full_name"] == "tharunekam/math-work", "repository event")
    need(observed_run["status"] == "completed" and observed_run["conclusion"] == "success", "successful run")
    need(observed_job["run_id"] == run_id and observed_job["head_sha"] == commit, "job source identity")
    need(observed_job["head_branch"] == observed_run["head_branch"] and observed_job["run_attempt"] == observed_run["run_attempt"], "job branch/attempt")
    need(observed_job["name"] == "surrogate" and observed_job["workflow_name"] == observed_run["name"], "job identity")
    need(observed_job["status"] == "completed" and observed_job["conclusion"] == "success", "successful job")
    need(all(s["status"] == "completed" and s["conclusion"] == "success" for s in observed_job["steps"]), "successful job steps")
    need(metadata["name"] == f"e358-surrogate-0366-{run_id}-{observed_run['run_attempt']}", "artifact run/attempt identity")

    def git_bytes(ref, path):
        return subprocess.check_output(["git", "-C", str(repo), "show", ref + ":" + path])

    with zipfile.ZipFile(run / "artifact.zip") as archive:
        members = archive.namelist()
        need(len(members) == len(set(members)), "duplicate ZIP names")
        need(all(not n.startswith("/") and ".." not in Path(n).parts for n in members), "ZIP member path")
        need(archive.testzip() is None, "ZIP CRC")
        files = {n: archive.read(n) for n in members}
    entries = json.loads(files["artifact-manifest.json"])["files"]
    need(len(entries) == len(members) - 1, "manifest count")
    need({e["path"] for e in entries} == set(members) - {"artifact-manifest.json"}, "manifest inventory")
    for entry in entries:
        data = files[entry["path"]]
        need(len(data) == entry["bytes"] and sha(data) == entry["sha256"], "member hash " + entry["path"])

    binding = json.loads(files["source-authentication.json"])
    need(binding["harness_commit"] == commit and binding["baseline_commit"] == BASE, "source commits")
    for name in ["check.py", "source-bindings.json"]:
        need(files[name] == git_bytes(commit, "verification/erdos358/session-0366/" + name), "committed " + name)
    need(sha(files["check.py"]) == binding["driver_sha256"], "driver binding")
    need(sha(files["source-bindings.json"]) == binding["manifest_sha256"], "manifest binding")
    sources = json.loads(files["source-bindings.json"])["sources"]
    need([s["module"] for s in sources] == list(NAMES), "module inventory")
    declaration_counts = {}
    for source in sources:
        module = source["module"]
        original = git_bytes(BASE, source["original_path"])
        candidate = git_bytes(commit, source["candidate_path"])
        need(files[module + ".lean"] == candidate, "committed candidate " + module)
        need(sha(original) == source["original_sha256"] and len(original) == source["original_bytes"], "original bytes")
        need(source["original_commit"] == BASE, "original commit")
        git_blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
        need(git_blob == source["original_blob"], "original Git blob")
        need(sha(candidate) == source["candidate_sha256"] and len(candidate) == source["candidate_bytes"], "candidate bytes")
        pattern = rb"(?m)^(?:(?:private|noncomputable)\s+)*(?:theorem|def)\s+[\s\S]*?:="
        old_headers = [b" ".join(h.split()) for h in re.findall(pattern, original)]
        new_headers = [b" ".join(h.split()) for h in re.findall(pattern, candidate)]
        if module == "MoserSublinearError":
            matching = [h for h in old_headers if h.startswith(b"theorem maxLength_prefix ")]
            need(len(matching) == 1 and matching[0].count(b"0<maxLength") == 1, "documented original lexical collision")
            old_headers = [h.replace(b"0<maxLength", b"0 < maxLength") if h == matching[0] else h for h in old_headers]
        need(old_headers == new_headers, "declaration signature preservation " + module)
        need(not re.search(rb"\b(?:sorry|admit|axiom)\b", candidate), "prohibited source token")
        need(not re.search(rb"^\s*(?:unsafe|opaque)\b", candidate, re.M), "unsupported declaration")
        need([l for l in original.splitlines() if l.startswith(b"import ")] ==
             [l for l in candidate.splitlines() if l.startswith(b"import ")], "original imports")
        declaration_counts[module] = len(old_headers)

    runtime = json.loads(files["runtime-pins.json"])
    need(runtime["formal_conjectures"] == FC and runtime["mathlib"] == MATHLIB, "environment source pins")
    need("4.33.1" in runtime["lean_version"] and LEAN in runtime["lean_version"], "Lean version")
    need(runtime["lean_sha256"] == "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550", "Lean binary")
    need(runtime["leanchecker_sha256"] == "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0", "kernel checker binary")
    manifest = (Path(__file__).resolve().parent / "environment-lake-manifest.json").read_bytes()
    need(sha(manifest) == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9", "pinned package manifest")
    need(runtime["lake_manifest_sha256"] == sha(manifest), "recorded manifest")
    need(runtime["packages"] == {p["name"]: p["rev"] for p in json.loads(manifest)["packages"]}, "all package pins")
    result = json.loads(files["module-results.json"])
    need(result["status"] == "ACCEPTED_RESEARCH" and "failure.json" not in files, "complete success")
    need(result["registered_H2_proved"] is False and result["stock_verdict"] is None, "research boundary")
    need(sha(files["source-authentication.json"]) == result["source_authentication_sha256"], "final source binding")
    need(sha(files["runtime-pins.json"]) == result["runtime_pins_sha256"], "final environment binding")
    need([m["module"] for m in result["modules"]] == list(NAMES), "complete accepted inventory")
    commands = json.loads(files["commands.json"])
    need(len(commands) == 12 and len({c["name"] for c in commands}) == 12, "complete command inventory")
    by_name = {c["name"]: c for c in commands}
    audit_count = 0
    for module in result["modules"]:
        name = module["module"]
        expected = {
            "compile": ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o", name + ".olean", name + ".lean"],
            "axioms": ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "Audit_" + name + ".lean"],
            "kernel": ["leanchecker", "-v", name],
        }
        for suffix, argv in expected.items():
            key = name + "-" + suffix
            command = by_name[key]
            need(command["argv"] == argv and command["exit_code"] == 0, "exact passing command " + key)
            timeout = "300s" if suffix == "axioms" else "600s"
            executed = ["/usr/bin/time", "-v", "-o", WORK + "/result/" + key + ".resources",
                        "timeout", "--kill-after=30s", timeout, *argv]
            need(command["executed_argv"] == executed and command["cwd"] == WORK + "/stage", "executed command/cwd")
            packages = ["Cli", "batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient", "plausible", "mathlib"]
            lean_path = [WORK + "/formal/.lake/packages/" + p + "/.lake/build/lib/lean" for p in packages]
            lean_path += [WORK + "/formal/.lake/build/lib/lean", "/home/runner/work/_temp/lean-4.33.1-linux/lib/lean", WORK + "/stage"]
            need(command["LEAN_PATH"].split(":") == lean_path, "exact import environment")
            for ext in ["stdout", "stderr", "resources"]:
                need(sha(files[key + "." + ext]) == command[ext + "_sha256"], "command evidence hash")
            need(files[key + ".stderr"] == b"", "stderr " + key)
            resources = files[key + ".resources"].decode().splitlines()
            need('\tCommand being timed: "' + " ".join(executed[4:]) + '"' in resources, "timed command")
            need("\tExit status: 0" in resources, "resource exit status")
            if suffix == "kernel":
                need("replaying " + name in files[key + ".stdout"].decode().splitlines(), "independent replay marker")
            else:
                messages = [json.loads(line) for line in files[key + ".stdout"].splitlines() if line.strip()]
                need(not any(m.get("severity") in {"error", "warning"} for m in messages), "strict diagnostic")
        need([a["name"] for a in module["axioms"]] == ["Erdos358PrimeBlocks." + n for n in NAMES[name]], "axiom inventory")
        audits = [json.loads(line) for line in files[name + "-axioms.stdout"].splitlines() if line.strip()]
        generated = "import " + name + "\n\n" + "\n".join("#print axioms Erdos358PrimeBlocks." + n for n in NAMES[name]) + "\n"
        need(files["Audit_" + name + ".lean"] == generated.encode(), "generated audit source")
        need(len(audits) == len(NAMES[name]), "exact audit report count")
        lines = files["Audit_" + name + ".lean"].decode().splitlines()
        for axiom in module["axioms"]:
            full = axiom["name"]
            line = lines.index("#print axioms " + full) + 1
            matched = [m for m in audits if m.get("severity") == "information"
                       and Path(m.get("fileName", "")).name == "Audit_" + name + ".lean"
                       and m.get("pos") == {"line": line, "column": 0}
                       and m.get("data", "").startswith("'" + full + "' ")]
            need(len(matched) == 1, "unique named report " + full)
            text = " ".join(matched[0]["data"].split())
            match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", text)
            no_axioms = text == "'" + full + "' does not depend on any axioms"
            need(no_axioms or match is not None, "axiom report syntax")
            used = [] if no_axioms else [s.strip() for s in match[1].split(",") if s.strip()]
            need(set(used) <= ALLOWED and used == axiom["axioms"] and text == axiom["report"], "permitted axiom set")
            audit_count += 1
        need(module["source_sha256"] == sha(files[name + ".lean"]), "accepted source")
        need(module["status"] == "ACCEPTED_RESEARCH" and module["warnings"] == 0, "accepted clean module")
        need(all(module[k] is True for k in ["strict_warning_check", "synchronous_elaboration", "independent_kernel"]), "module gates")
        need(any(o["path"] == name + ".olean" for o in module["objects"]), "compiled object")
        for obj in module["objects"]:
            need(sha(files[obj["path"]]) == obj["sha256"] and len(files[obj["path"]]) == obj["bytes"], "object bytes")
    output = {"session_id": "sess-20261211-2239-0366", "status": "AUTHENTICATED_RESEARCH_RESULT",
              "source_commit": commit, "run_id": run_id, "job_id": observed_job["id"], "run_attempt": observed_run["run_attempt"], "artifact_id": metadata["id"],
              "artifact_sha256": sha(raw), "ZIP_members_checked": len(members), "declaration_counts": declaration_counts,
              "public_axiom_reports_checked": audit_count, "strict_compile_commands": 4, "independent_kernel_commands": 4,
              "authenticator_sha256": sha(Path(__file__).read_bytes()), "workflow_sha256": sha(git_bytes(commit, WORKFLOW)),
              "github_run_sha256": sha((run / "github-run.json").read_bytes()),
              "github_job_sha256": sha((run / "github-job.json").read_bytes()),
              "github_artifact_sha256": sha((run / "github-artifact.json").read_bytes()),
              "header_layout_repair": {"module": "MoserSublinearError", "declaration": "maxLength_prefix", "before": "0<maxLength", "after": "0 < maxLength"},
              "module_results": [{"module": m["module"], "source_sha256": m["source_sha256"],
                                  "olean_sha256": next(o["sha256"] for o in m["objects"] if o["path"] == m["module"] + ".olean")}
                                 for m in result["modules"]],
              "registered_H2_proved": False, "stock_verdict": None, "local_Lean_execution": False}
    (run / "authentication.json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
