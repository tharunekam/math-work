"""Check the optimized Green14 H2 proof from a single-file fork commit against the canonical parent."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil

WORKSPACE = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
PACKET = Path(__file__).resolve().parent
EVIDENCE = WORKSPACE / "evidence"
CHECKER = WORKSPACE / "checker"
FORMAL = WORKSPACE / "formal"
SUBMISSION = WORKSPACE / "submission"
SUPPORT = WORKSPACE / "support"
RESULTS = WORKSPACE / "results"
WORKFLOW = ".github/workflows/w42-green14-h2-optimized-check.yml"
SUPPORT_DIR = SUPPORT / "cleanup/mo387302-checker-refresh-20261204"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def event(phase, event_name, **fields):
    print(json.dumps({"at": dt.datetime.now(dt.timezone.utc).isoformat(), "phase": phase,
                      "event": event_name, **fields}), flush=True)


def main():
    RESULTS.mkdir()
    request = json.loads((PACKET / "request.json").read_text())
    helper = SUPPORT_DIR / "verify.py"
    if sha256(helper) != request["support_driver_sha256"]:
        raise ValueError("Verification support driver differs from the reviewed version")
    support = runpy.run_path(str(helper))
    require = support["require"]
    git = support["git"]
    checked_file = support["checked_file"]
    write_json = support["write_json"]
    read_json = support["read_json"]
    outcome = {"status": "incomplete", "official_checked": False, "evidence_commit": os.environ["GITHUB_SHA"],
               "run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "checker_commit": request["checker_commit"], "formal_commit": request["formal_commit"],
               "clean_head": request["clean_head"], "files": []}
    try:
        for source, name in [(PACKET / "request.json", "request.json"), (PACKET / "check.py", "check.py"),
                             (EVIDENCE / WORKFLOW, "workflow.yml")]:
            shutil.copyfile(source, RESULTS / name)
        for repo, ref in [(CHECKER, request["checker_commit"]), (FORMAL, request["formal_commit"]),
                          (SUPPORT, request["support_commit"]), (SUBMISSION, request["clean_head"]),
                          (EVIDENCE, outcome["evidence_commit"])]:
            require(git(repo, "rev-parse", "HEAD") == ref, "wrong checkout: " + repo.name)
            require(not git(repo, "status", "--porcelain", "--untracked-files=all"), "dirty checkout: " + repo.name)
        parent = request["parent"]
        files = request["files"]
        require(len(files) == 1, "expected exactly one optimized H2 proof")
        h2 = files[0]
        exact_problem = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2"
        exact_target = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2"
        require(h2["label"] == "h2" and h2["path"] == "proofs/" + exact_problem + ".lean"
                and h2["expected_lint"]["problem"] == exact_problem
                and h2["expected_lint"]["target"] == exact_target
                and h2["expected_lint"]["type"] == "step"
                and h2["expected_lint"]["theorem"] == "OMA.solution",
                "input must be the registered optimized H2 proof")
        require((h2["bytes"], h2["sha256"], h2["git_blob"]) == (
            426435, "c52c314e84d8184e2d7982e3eed20b409975c3652c0ee536cd00cfc6064dc22b",
            "52faab45e5c6a64ffd9ff79f2fbe994d0bb9977a"), "H2 source identity changed")
        require(git(SUBMISSION, "rev-list", "--parents", "-1", "HEAD").split()
                == [request["clean_head"], request["checker_commit"]], "submission has another parent")
        require(git(SUBMISSION, "rev-parse", "HEAD^{tree}") == request["clean_tree"], "wrong submission tree")
        changed = git(SUBMISSION, "diff-tree", "--no-commit-id", "-r", "--name-status", "--no-renames",
                      request["checker_commit"], request["clean_head"]).splitlines()
        require(sorted(changed) == sorted("A\t" + r["path"] for r in files), "unexpected submission changes")
        for row in files:
            expected = row["expected_lint"]
            require(expected["file"] == row["path"] and expected["prerequisite"] == parent["path"],
                    "input and expected target disagree")
            require(not git(CHECKER, "ls-tree", "HEAD", "--", row["path"]), "canonical file already exists")
            require(row["bytes"] <= 524288, "oversize submission")
            checked_file(SUBMISSION, row["path"], row)
        checked_file(CHECKER, parent["path"], parent)
        checked_file(PACKET, "submission.lean", h2)
        write_json(RESULTS / "submission.json", {"head": request["clean_head"], "tree": request["clean_tree"],
                   "parent": request["checker_commit"], "changes": changed})
        require(read_json(CHECKER / "data/catalog.json")["meta"]["upstreamCommit"] == request["formal_commit"],
                "official catalog specifies another runtime")

        # Every ancestor is read from the clean canonical checkout. Only the submitted proof is copied into it.
        parts = h2["expected_lint"]["problem"].split(".")
        ancestors = ["reductions/" + ".".join(parts[:i + 1]) + ".lean"
                     for i, part in enumerate(parts) if part.startswith("R") and part[1:].isdigit()]
        paths = sorted(support["TRUSTED_PATHS"] | set(ancestors) | {"statements/Green14.W_3_15.lean",
                                                                   "tools/step-disproofs-enabled"})
        tracked = git(CHECKER, "ls-tree", "HEAD", "--", *paths).splitlines()
        identities = {row.split("\t")[1]: row.split("\t")[0].split()[2] for row in tracked}
        require(support["TRUSTED_PATHS"] | set(ancestors) <= identities.keys(), "missing official input")
        require(identities[parent["path"]] == parent["git_blob"], "canonical parent blob differs")
        def canonical_inputs():
            return [checked_file(CHECKER, path, {"git_blob": blob}) for path, blob in sorted(identities.items())]
        before = canonical_inputs()
        write_json(RESULTS / "canonical-inputs-before.json", before)
        shutil.copyfile(CHECKER / "tools/check.sh", RESULTS / "canonical-check.sh")
        write_json(RESULTS / "canonical-trees.json", {name: git(CHECKER, "rev-parse", "HEAD:" + name)
                                                      for name in ("tools", "data", "statements", "reductions", "proofs")})
        shutil.copyfile(CHECKER / parent["path"], RESULTS / "canonical-parent.lean")
        env = {k: v for k, v in os.environ.items() if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and k not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
        env["OMA_FC"] = str(FORMAL)
        def run(command, cwd, label, timeout):
            event(label, "started", argv=command)
            rc = support["invoke"](command, cwd, RESULTS, label, env, timeout)
            event(label, "finished", exit_code=rc)
            return rc
        runtime = request["runtime"]
        installer = SUPPORT_DIR / "inputs/runtime/elan-init.sh"
        require(sha256(installer) == runtime["elan_installer_sha256"], "installer digest differs")
        require(sha256(FORMAL / "lake-manifest.json") == runtime["lake_manifest_sha256"]
                and (FORMAL / "lean-toolchain").read_text().strip() == runtime["lean_toolchain"], "runtime lock differs")
        require(run(["sh", str(installer), "-y", "--no-modify-path", "--default-toolchain", "none"],
                    FORMAL, "elan-install", 480) == 0, "elan installation failed")
        require(run(["elan", "--version"], FORMAL, "elan-version", 60) == 0, "elan version unavailable")
        require(run(["elan", "toolchain", "install", runtime["lean_toolchain"]], FORMAL, "lean-install", 540) == 0,
                "Lean installation failed")
        require(run(["lake", "exe", "cache", "get"], FORMAL, "cache", 1200) == 0, "dependency acquisition failed")
        runtime_before = support["runtime_snapshot"](FORMAL, request)
        write_json(RESULTS / "runtime-before.json", runtime_before)
        require(run(["lean", "--version"], FORMAL, "lean-version", 60) == 0, "Lean version unavailable")
        version = (RESULTS / "lean-version.stdout.log").read_text().strip()
        require("version 4.33.1" in version and runtime["lean_compiler_commit"][:8] in version, "wrong Lean version")
        require(run(["elan", "which", "lean"], FORMAL, "lean-location", 60) == 0, "Lean location unavailable")
        compiler = Path((RESULTS / "lean-location.stdout.log").read_text().strip())
        write_json(RESULTS / "compiler.json", {"version": version, "path": str(compiler), "sha256": sha256(compiler)})
        for row in files:
            label = row["label"]
            directory = RESULTS / label
            directory.mkdir()
            expected = row["expected_lint"]
            entry = {"path": row["path"], "sha256": row["sha256"], "target": expected["target"],
                     "accepted": False}
            outcome["files"].append(entry)
            target = CHECKER / row["path"]
            try:
                # Runtime packages are shared at their pinned revisions. Each Lean project, build
                # directory and staging area is fresh so one submission cannot supply another.
                project = WORKSPACE / ("formal-" + label)
                require(run(["git", "worktree", "add", "--quiet", "--detach", str(project), request["formal_commit"]],
                            FORMAL, "runtime-worktree-" + label, 120) == 0, "cannot create isolated runtime")
                (project / ".lake").mkdir(exist_ok=True)
                (project / ".lake/packages").symlink_to(FORMAL / ".lake/packages", target_is_directory=True)
                child_env = dict(env, OMA_FC=str(project))
                write_json(directory / "checker-policy.json", {
                    "canonical_check_sh_sha256": sha256(CHECKER / "tools/check.sh"),
                    "OMA_variables": {k: v for k, v in child_env.items() if k.startswith("OMA_")},
                    "outer_process_watchdog_seconds": request["execution"]["outer_process_watchdog_seconds"]})
                require(git(CHECKER, "status", "--porcelain", "--untracked-files=all") == "",
                        "checker workspace contains another input")
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(SUBMISSION / row["path"], target)
                shutil.copyfile(target, directory / "source.lean")
                checked_file(CHECKER, row["path"], row)
                require(git(CHECKER, "status", "--porcelain", "--untracked-files=all") == "?? " + row["path"],
                        "more than the submitted file was staged")
                event("lint", "started", path=row["path"])
                lint_rc = support["invoke"](["python3", "-I", "tools/lint.py", row["path"], "data/catalog.json"],
                                             CHECKER, directory, "lint", child_env, 120)
                event("lint", "finished", path=row["path"], exit_code=lint_rc)
                entry["lint_exit"] = lint_rc
                require(lint_rc == 0, "official lint failed")
                support["inspect_lint"](read_json(directory / "lint.stdout.log"), expected)
                verdict_path = directory / "verdict.json"
                event("official-check", "started", path=row["path"])
                rc = support["invoke"](["bash", "tools/check.sh", row["path"], str(verdict_path)],
                                       CHECKER, directory, "official-check", child_env,
                                       request["execution"]["outer_process_watchdog_seconds"])
                event("official-check", "finished", path=row["path"], exit_code=rc)
                entry["official_check_exit"] = rc
                verdict = read_json(verdict_path)
                entry.update(verdict=verdict.get("verdict"), verdict_sha256=sha256(verdict_path))
                axioms = support["accepted_axioms"](verdict, expected, rc)
                require(verdict.get("polarity") == "proof" and verdict.get("kind") == "known", "unexpected proof kind")
                checked_file(CHECKER, row["path"], row)
                require(not git(CHECKER, "diff", "--name-only", "HEAD", "--"), "canonical sources changed")
                project_snapshot = support["runtime_snapshot"](project, request)
                write_json(directory / "runtime-after.json", project_snapshot)
                require(runtime_before == project_snapshot, "isolated runtime identities changed")
                entry.update(accepted=True, axioms=axioms)
            except Exception as error:
                entry["error"] = str(error)
            finally:
                target.unlink(missing_ok=True)
                write_json(directory / "summary.json", entry)
                print(json.dumps(entry), flush=True)
        after = canonical_inputs()
        write_json(RESULTS / "canonical-inputs-after.json", after)
        require(after == before and not git(CHECKER, "status", "--porcelain", "--untracked-files=all"),
                "canonical checkout changed")
        runtime_after = support["runtime_snapshot"](FORMAL, request)
        write_json(RESULTS / "runtime-after.json", runtime_after)
        require(runtime_before == runtime_after, "runtime identities changed")
        require(all(row["accepted"] for row in outcome["files"]), "at least one file did not pass")
        outcome.update(status="accepted", official_checked=True, lean=version)
    except Exception as error:
        outcome["error"] = str(error)
        raise
    finally:
        write_json(RESULTS / "summary.json", outcome)
        print(json.dumps(outcome), flush=True)


if __name__ == "__main__":
    main()
