"""Check the three original child reductions against the newly canonical parent."""
import hashlib
import json
import os
import runpy
import shutil
from pathlib import Path

workspace = Path(os.environ["GITHUB_WORKSPACE"])
evidence = workspace / "evidence"
checker = workspace / "checker"
formal = workspace / "formal"
results = workspace / "results"
packet = Path(__file__).resolve().parent
request = json.loads((packet / "request.json").read_text())
driver = evidence / "cleanup/mo387302-checker-refresh-20261204/verify.py"
if hashlib.sha256(driver.read_bytes()).hexdigest() != "8408b903d1314c08a8409f139ac04570333fad48241a39368370bf3dfab471c4":
    raise ValueError("Verification support driver differs from its immutable archive")
support = runpy.run_path(str(driver))
require = support["require"]
git = support["git"]
checked_file = support["checked_file"]
invoke = support["invoke"]
read_json = support["read_json"]
write_json = support["write_json"]

def file_digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    require(git(evidence, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "wrong evidence checkout")
    require(git(checker, "rev-parse", "HEAD") == request["checker_commit"], "wrong canonical checkout")
    require(git(formal, "rev-parse", "HEAD") == request["formal_commit"], "wrong runtime checkout")
    require(read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"] == request["formal_commit"],
            "canonical catalog specifies another Formal Conjectures runtime")
    require(file_digest(formal / "lake-manifest.json") == request["runtime"]["lake_manifest_sha256"],
            "runtime package lock differs")
    require((formal / "lean-toolchain").read_text().strip() == request["runtime"]["lean_toolchain"],
            "runtime toolchain differs")
    parent = request["parent_path"]
    require(git(checker, "rev-parse", "HEAD:" + parent) == request["parent_blob"], "canonical parent blob differs")
    parent_identity = checked_file(checker, parent, {"git_blob": request["parent_blob"], "sha256": request["parent_sha256"]})
    require(not git(checker, "diff", "--name-only", "HEAD", "--"), "dirty checker checkout")
    require(not git(formal, "diff", "--name-only", "HEAD", "--"), "dirty runtime checkout")
    shutil.copyfile(packet / "request.json", results / "request.json")
    shutil.copyfile(checker / parent, results / "canonical-parent.lean")
    write_json(results / "parent.json", parent_identity)
    inputs = []
    for row in request["candidates"]:
        require(not git(checker, "ls-tree", "HEAD", "--", row["path"]), "child already on canonical main: " + row["path"])
        identity = checked_file(evidence, row["source"], row)
        require(identity["bytes"] <= 524288, "candidate exceeds the size limit")
        require(file_digest(evidence / row["receipt"]) == row["receipt_sha256"], "archived checker receipt differs")
        inputs.append(identity)
    write_json(results / "inputs.json", inputs)
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_")) and k not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
    env["OMA_FC"] = str(formal)
    require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0,
            "pinned dependency and cache setup failed")
    before = support["runtime_snapshot"](formal, request)
    write_json(results / "runtime-before.json", before)
    require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0, "Lean identity unavailable")
    version = (results / "lean-version.stdout.log").read_text().strip()
    require("version 4.33.1" in version and request["runtime"]["lean_compiler_commit"][:8] in version,
            "Lean compiler identity differs")
    completed = []
    failed = []
    for row in request["candidates"]:
        directory = results / str(row["seq"])
        directory.mkdir()
        target_file = checker / row["path"]
        expected = read_json(evidence / row["receipt"])
        try:
            require(not target_file.exists(), "unexpected working-tree child")
            shutil.copyfile(evidence / row["source"], target_file)
            shutil.copyfile(target_file, directory / "source.lean")
            checked_file(checker, row["path"], row)
            require(invoke(["python3", "-I", "tools/lint.py", row["path"], "data/catalog.json"], checker,
                           directory, "lint", env, 120) == 0, "official lint failed")
            support["inspect_lint"](read_json(directory / "lint.stdout.log"), expected)
            verdict_file = directory / "verdict.json"
            rc = invoke(["bash", "tools/check.sh", row["path"], str(verdict_file)], checker,
                        directory, "official-check", env, 1800)
            verdict = read_json(verdict_file)
            axioms = support["accepted_axioms"](verdict, expected, rc)
            checked_file(checker, row["path"], row)
            check = {"seq": row["seq"], "path": row["path"], "proof_sha256": row["sha256"],
                     "target": verdict["target"], "axioms": axioms, "verdict": verdict["verdict"],
                     "verdict_sha256": file_digest(verdict_file), "exit_code": rc}
            completed.append(check)
            print(json.dumps(check), flush=True)
        except Exception as error:
            failed.append({"seq": row["seq"], "error": str(error)})
            print(json.dumps(failed[-1]), flush=True)
        finally:
            target_file.unlink(missing_ok=True)
    checked_file(checker, parent, {"git_blob": request["parent_blob"], "sha256": request["parent_sha256"]})
    require(not git(checker, "diff", "--name-only", "HEAD", "--"), "checker or canonical inputs changed")
    after = support["runtime_snapshot"](formal, request)
    require(before == after, "runtime identities changed")
    write_json(results / "runtime-after.json", after)
    summary = {"evidence_commit": os.environ["GITHUB_SHA"], "canonical": request["checker_commit"],
               "formal": request["formal_commit"], "lean": version, "completed": completed, "failed": failed}
    write_json(results / "summary.json", summary)
    require(len(completed) == 3 and not failed, "all three official checks must pass")


if __name__ == "__main__":
    main()
