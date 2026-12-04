"""Check one Green14 reduction or proof on its exact verification phase."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

WORKSPACE = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
PACKET = Path(__file__).resolve().parent
EVIDENCE = WORKSPACE / "evidence"
CHECKER = WORKSPACE / "checker"
FORMAL = WORKSPACE / "formal"
ARCHIVE = WORKSPACE / "archive"
SUBMISSION = ARCHIVE / "verification/oma-recovery-20261203/followup/green14"
SUPPORT = WORKSPACE / "support"
RESULTS = WORKSPACE / "results"
WORKFLOW = ".github/workflows/w42-green14-wave3-check.yml"
SUPPORT_DIR = SUPPORT / "cleanup/mo387302-checker-refresh-20261204"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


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
               "archive_commit": request["source_archive"]["commit"], "files": []}
    try:
        for source, name in [(PACKET / "request.json", "request.json"), (PACKET / "check.py", "check.py"),
                             (EVIDENCE / WORKFLOW, "workflow.yml")]:
            shutil.copyfile(source, RESULTS / name)
        for repo, ref in [(CHECKER, request["checker_commit"]), (FORMAL, request["formal_commit"]),
                          (SUPPORT, request["support_commit"]), (ARCHIVE, request["source_archive"]["commit"]),
                          (EVIDENCE, outcome["evidence_commit"])]:
            require(git(repo, "rev-parse", "HEAD") == ref, "wrong checkout: " + repo.name)
            require(not git(repo, "status", "--porcelain", "--untracked-files=all"), "dirty checkout: " + repo.name)
        parent = request["parent"]
        first = request["accepted_prerequisites"]
        second = request["wave2_prerequisites"]
        prerequisites = first + second
        wave_reductions = request["reductions"]
        proofs = request["proofs"]
        for group, ids in [(first, [11236, 11249]), (second, [11233, 11235, 11238, 11243, 11244, 11248]),
                           (wave_reductions, [11234, 11237, 11242, 11246, 11247]),
                           (proofs, [11190, 11191, 11192, 11193, 11197, 11198, 11199, 11200, 11203,
                                     11204, 11205, 11219, 11220, 11221, 11228, 11229, 11230, 11231])]:
            require([r["original_receipt"] for r in group] == ids, "wrong inventory")
        stage = os.environ["W42_STAGE"]
        require(stage in ("reductions", "proofs"), "unknown check phase")
        matrix = wave_reductions if stage == "reductions" else proofs
        reductions = prerequisites if stage == "reductions" else prerequisites + wave_reductions
        expected_phase = request["reduction_base_tree"] if stage == "reductions" else request["proof_base_tree"]
        chosen = {r["original_receipt"]: r for r in matrix}[int(os.environ["W42_ORIGINAL_RECEIPT"])]
        outcome.update(stage=stage, receipt=chosen["original_receipt"])
        print(json.dumps({"phase": stage, "event": "started", "receipt": chosen["original_receipt"]}), flush=True)
        prior_repo = WORKSPACE / "prior-accepted"
        source_commit = "698602622ea57c4970dbf3040e23ce9a38cababb"
        require(git(prior_repo, "rev-parse", "HEAD") == source_commit, "wrong prior evidence checkout")
        def exact_verdict(verdict, expected, rc, expected_axioms):
            axioms = support["accepted_axioms"](verdict, expected, rc)
            require(verdict.get("kind") == "known" and verdict.get("polarity") == "proof"
                    and all(verdict.get(key) == val for key, val in expected.items()),
                    "official result identifies another obligation")
            require(set(axioms) == set(expected_axioms), "audited axioms differ from expected")
            lines = verdict["log"].splitlines()
            theorem_line = "'" + expected["theorem"] + "' depends on axioms: ["
            require(len(lines) >= 2 and re.fullmatch(r"OMA_AUDIT_[0-9a-f]{32}", lines[-2])
                    and lines[-1].startswith(theorem_line) and lines[-1].endswith("]"),
                    "missing final nonce-bound theorem audit")
            return axioms, lines[-2]

        verified_prior = []
        for r in first:
            binding = r["accepted_source_verdict"]
            require(binding["run"] == 47419482109 and binding["evidence_commit"] == source_commit,
                    "prior receipt provenance changed")
            raw_path = prior_repo / binding["path"]
            v = read_json(raw_path)
            require(sha256(raw_path) == binding["verdict_sha256"], "prior raw verdict digest differs")
            checked_file(prior_repo, str(Path(binding["path"]).parent / "source.lean"), r)
            prior_summary = read_json(raw_path.parent / "summary.json")
            require(prior_summary["accepted"] and prior_summary["official_check_exit"] == 0
                    and prior_summary["sha256"] == r["sha256"]
                    and prior_summary["verdict_sha256"] == binding["verdict_sha256"]
                    and prior_summary["original_receipt"] == r["original_receipt"], "prior summary differs")
            _, prior_nonce = exact_verdict(v, r["expected_lint"], prior_summary["official_check_exit"], ["propext"])
            verified_prior.append({"seq": r["original_receipt"], "git_blob": r["git_blob"],
                                   "source_sha256": r["sha256"], "raw_verdict_sha256": sha256(raw_path),
                                   "audit_nonce": prior_nonce})
        wave2_receipts = WORKSPACE / "wave2-receipts"
        require(git(wave2_receipts, "rev-parse", "HEAD") == request["wave2_receipt_evidence_commit"],
                "wrong wave-two receipt archive")
        for r in second:
            seq = r["original_receipt"]
            binding = r["accepted_source_verdict"]
            require(isinstance(binding, dict), "missing fresh wave-two receipt " + str(seq))
            run_id = binding["run"]
            require(type(run_id) is int and run_id > 0 and re.fullmatch("[0-9a-f]{40}", binding["request_commit"]),
                    "invalid wave-two run binding")
            directory = wave2_receipts / support["safe_relative"](binding["artifact_root"])
            require(directory.resolve().is_relative_to(wave2_receipts.resolve()), "wave-two receipt path escaped")
            stage_result = read_json(directory / "summary.json")
            phase = read_json(directory / "phase.json")
            expected = r["expected_lint"]
            require(stage_result["status"] == "accepted" and stage_result["official_checked"] is True
                    and stage_result["stage"] == "reductions" and stage_result["receipt"] == seq
                    and stage_result["evidence_commit"] == binding["request_commit"]
                    and stage_result["run"] == str(run_id)
                    and stage_result["checker_commit"] == request["checker_commit"]
                    and stage_result["formal_commit"] == request["formal_commit"], "wrong prerequisite run")
            require(phase["canonical"] == request["checker_commit"] and phase["matrix_stage"] == "reductions"
                    and phase["file"] == r["path"] and phase["phase_tree"] == request["wave2_reduction_base_tree"]
                    and phase["one_file_tree"] == r["wave2_one_file_tree"], "wrong prerequisite phase or input tree")
            part = directory / str(seq)
            checked_file(part, "source.lean", r)
            summary = read_json(part / "summary.json")
            require(stage_result["files"] == [summary] and summary["accepted"] is True and summary["lint_exit"] == 0
                    and summary["sha256"] == r["sha256"] and summary["path"] == r["path"]
                    and summary["original_receipt"] == seq and summary["theorem"] == expected["theorem"],
                    "wrong prerequisite file summary")
            raw = part / "verdict.json"
            require(sha256(raw) == binding["verdict_sha256"] == summary["verdict_sha256"], "wrong raw verdict digest")
            invocation = read_json(part / "official-check.invocation.json")
            policy = read_json(part / "checker-policy.json")
            require(invocation["exit_code"] == summary["official_check_exit"] == 0
                    and invocation["timed_out"] is False and invocation["argv"][:3] == ["bash", "tools/check.sh", r["path"]]
                    and len(invocation["argv"]) == 4
                    and list(policy["OMA_variables"]) == ["OMA_FC"]
                    and policy["canonical_check_sh_sha256"] == sha256(CHECKER / "tools/check.sh"),
                    "prerequisite check did not use the pinned policy")
            _, nonce = exact_verdict(read_json(raw), expected, invocation["exit_code"], ["propext"])
            require(nonce == summary["audit_nonce"], "wrong prerequisite audit nonce")
            verified_prior.append({"seq": seq, "run": run_id, "git_blob": r["git_blob"], "source_sha256": r["sha256"],
                                   "raw_verdict_sha256": sha256(raw), "audit_nonce": nonce})
        write_json(RESULTS / "accepted-prerequisites.json", verified_prior)
        problem_id = Path(chosen["path"]).stem
        target_id = problem_id.rsplit(".", 1)[0] if stage == "reductions" else problem_id
        parent_id, hypothesis = target_id.rsplit(".", 1)
        expected = chosen["expected_lint"]
        reduction = next(r for r in reductions if r["path"] == chosen["prerequisite"]["path"])
        theorem = "OMA.R_" + problem_id.replace(".", "_") + ".main" if stage == "reductions" else "OMA.solution"
        require(chosen["path"] == f"{stage}/{problem_id}.lean" and expected["file"] == chosen["path"]
                and expected["problem"] == problem_id and expected["type"] == ("reduction" if stage == "reductions" else "step")
                and expected["prerequisite"] == reduction["path"] == f"reductions/{parent_id}.lean"
                and chosen["prerequisite"]["git_blob"] == reduction["git_blob"]
                and expected["target"] == "OMA.R_" + parent_id.replace(".", "_") + "." + hypothesis
                and expected["theorem"] == theorem and expected["needsReduction"] == parent_id
                and expected["imports"] == "OMAReductions.R_" + parent_id.replace(".", "_"),
                "wrong submitted theorem or prerequisite")
        base = request["checker_commit"]
        require(git(CHECKER, "rev-parse", "HEAD^{tree}") == request["base_tree"], "wrong canonical tree")
        def changes(repo, old, new):
            return sorted(git(repo, "diff-tree", "--no-commit-id", "-r", "--name-status", "--no-renames",
                              old, new).splitlines())
        submitted = prerequisites + wave_reductions + proofs
        require(request["source_archive"]["path"] == str(SUBMISSION.relative_to(ARCHIVE)), "wrong archive root")
        with tempfile.TemporaryDirectory(prefix="verification-inventory-") as tmp:
            index_env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))
            def inventory_git(*args):
                return subprocess.check_output(["git", "-C", str(CHECKER), *args], env=index_env, text=True).strip()
            inventory_git("read-tree", base)
            for row in submitted:
                path = row["path"]
                require(row["bytes"] <= 524288 and not git(CHECKER, "ls-tree", base, "--", path),
                        "oversize or occupied candidate")
                checked_file(SUBMISSION, path, row)
                require(git(ARCHIVE, "rev-parse", "HEAD:" + request["source_archive"]["path"] + "/" + path)
                        == row["git_blob"], "archive path/blob mismatch")
                require(git(CHECKER, "hash-object", "-w", "--", str(SUBMISSION / path)) == row["git_blob"],
                        "incorrect candidate object")
                inventory_git("update-index", "--add", "--cacheinfo", f"100644,{row['git_blob']},{path}")
            inventory = inventory_git("write-tree", "--missing-ok")
        changed = changes(CHECKER, base, inventory)
        require(inventory == request["verification_tree"] and changed == sorted("A\t" + r["path"] for r in submitted),
                "unexpected verification inventory")
        base_inputs = read_json(CHECKER / "data/catalog.json")
        require(base_inputs["meta"]["upstreamCommit"] == request["formal_commit"], "catalog selects another runtime")
        checked_file(CHECKER, "tools/batch_pr.sh", {"git_blob": request["batch_pr_blob"]})
        # Match batch_pr.sh with_files: canonical plus precisely the accepted reduction blobs.
        for row in reductions:
            rel = row["path"]
            shutil.copyfile(SUBMISSION / rel, CHECKER / rel)
            checked_file(CHECKER, rel, row)
            require(git(CHECKER, "hash-object", "-w", "--", rel) == row["git_blob"], "wrong stored reduction blob")
            git(CHECKER, "update-index", "--add", "--cacheinfo", f"100644,{row['git_blob']},{rel}")
        phase_tree = git(CHECKER, "write-tree", "--missing-ok")
        require(phase_tree == expected_phase, "the reduction-phase tree differs")
        phase = git(CHECKER, "-c", "user.name=batch", "-c", "user.email=batch@localhost",
                    "commit-tree", phase_tree, "-p", base, "-m", "Green14 recovered reductions phase")
        git(CHECKER, "update-ref", "--no-deref", "HEAD", phase, base)
        phase_changes = changes(CHECKER, base, phase)
        require(phase_changes == sorted("A\t" + r["path"] for r in reductions), "unexpected phase change")
        require(not git(CHECKER, "status", "--porcelain", "--untracked-files=all"), "dirty reductions phase")
        # Reconstruct the commit tree check_one() gives each candidate. The trusted working tree stays at the phase tip.
        require(git(CHECKER, "hash-object", "-w", "--", str(SUBMISSION / chosen["path"])) == chosen["git_blob"],
                "wrong stored candidate blob")
        with tempfile.TemporaryDirectory(prefix="one-file-index-") as tmp:
            idx_env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))
            def index_git(*args):
                return subprocess.check_output(["git", "-C", str(CHECKER), *args], env=idx_env, text=True).strip()
            index_git("read-tree", phase)
            index_git("update-index", "--add", "--cacheinfo", f"100644,{chosen['git_blob']},{chosen['path']}")
            proof_tree = index_git("write-tree", "--missing-ok")
        require(proof_tree == chosen["check_tree"] and changes(CHECKER, phase, proof_tree) == ["A\t" + chosen["path"]],
                "one-file overlay differs from a one-file batch check")
        write_json(RESULTS / "phase.json", {"canonical": base, "canonical_tree": request["base_tree"],
                   "source_archive": request["source_archive"], "verification_tree": inventory, "changes": changed,
                   "phase": phase, "phase_tree": phase_tree, "phase_changes": phase_changes, "one_file_tree": proof_tree,
                   "file": chosen["path"], "matrix_stage": stage, "prior_wave1_run": 47419482109, "prior_wave2_runs": [r["accepted_source_verdict"]["run"] for r in second],
                   "batch_pr_blob": request["batch_pr_blob"]})
        parts = Path(parent["path"]).stem.split(".")
        ancestors = {"reductions/" + ".".join(parts[:i + 1]) + ".lean"
                     for i, part in enumerate(parts) if part.startswith("R") and part[1:].isdigit()}
        paths = sorted(support["TRUSTED_PATHS"] | ancestors | {"statements/Green14.W_3_15.lean",
                       "tools/batch_pr.sh", "tools/step-disproofs-enabled"})
        def trusted_ids(ref):
            tracked = git(CHECKER, "ls-tree", ref, "--", *paths).splitlines()
            return {r.split("\t")[1]: r.split("\t")[0].split()[2] for r in tracked}
        identities = trusted_ids(base)
        require(identities == trusted_ids(phase) and support["TRUSTED_PATHS"] | ancestors <= identities.keys(),
                "canonical checker, catalog or ancestors differ on the constructed phase")
        require(identities[parent["path"]] == parent["git_blob"], "wrong canonical parent")
        for name in ("tools", "data", "statements", "proofs"):
            require(git(CHECKER, "rev-parse", f"{base}:{name}") == git(CHECKER, "rev-parse", f"{phase}:{name}"),
                    "canonical input tree changed: " + name)
        def canonical_inputs():
            return ([checked_file(CHECKER, rel, {"git_blob": blob}) for rel, blob in sorted(identities.items())]
                    + [checked_file(CHECKER, r["path"], r) for r in reductions])
        before = canonical_inputs()
        locked = {r["path"]: r for r in request["canonical_inputs"]}
        observed = {r["path"]: r for r in before}
        require(len(locked) == 16 and all(observed.get(path) == row for path, row in locked.items()),
                "historical canonical input SHA-256, blob or size differs")
        write_json(RESULTS / "canonical-inputs-before.json", before)
        archive_inputs = RESULTS / "phase-reductions"
        archive_inputs.mkdir()
        for r in reductions:
            shutil.copyfile(CHECKER / r["path"], archive_inputs / Path(r["path"]).name)
        shutil.copyfile(CHECKER / "tools/check.sh", RESULTS / "canonical-check.sh")
        shutil.copyfile(CHECKER / "tools/batch_pr.sh", RESULTS / "canonical-batch-pr.sh")
        shutil.copyfile(CHECKER / parent["path"], RESULTS / "canonical-parent.lean")
        files = [chosen]
        env = {k: v for k, v in os.environ.items() if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and k not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
        env["OMA_FC"] = str(FORMAL)
        def run(command, cwd, label, timeout):
            print(json.dumps({"phase": label, "event": "started", "argv": command}), flush=True)
            rc = support["invoke"](command, cwd, RESULTS, label, env, timeout)
            print(json.dumps({"phase": label, "event": "finished", "exit_code": rc}), flush=True)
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
                print(json.dumps({"phase": "lint", "event": "started", "path": row["path"]}), flush=True)
                lint_rc = support["invoke"](["python3", "-I", "tools/lint.py", row["path"], "data/catalog.json"],
                                             CHECKER, directory, "lint", child_env, 120)
                print(json.dumps({"phase": "lint", "event": "finished", "exit_code": lint_rc}), flush=True)
                entry["lint_exit"] = lint_rc
                require(lint_rc == 0, "official lint failed")
                lint = read_json(directory / "lint.stdout.log")
                support["inspect_lint"](lint, expected)
                require(all(lint.get(k) == v for k, v in expected.items()), "lint obligation differs")
                verdict_path = directory / "verdict.json"
                print(json.dumps({"phase": "official-check", "event": "started", "path": row["path"]}), flush=True)
                rc = support["invoke"](["bash", "tools/check.sh", row["path"], str(verdict_path)],
                                       CHECKER, directory, "official-check", child_env,
                                       request["execution"]["outer_process_watchdog_seconds"])
                print(json.dumps({"phase": "official-check", "event": "finished", "exit_code": rc}), flush=True)
                entry["official_check_exit"] = rc
                verdict = read_json(verdict_path)
                entry.update(verdict=verdict.get("verdict"), verdict_sha256=sha256(verdict_path))
                axioms, audit_nonce = exact_verdict(verdict, expected, rc, row["expected_axioms"])
                checked_file(CHECKER, row["path"], row)
                require(not git(CHECKER, "diff", "--name-only", "HEAD", "--"), "canonical sources changed")
                project_snapshot = support["runtime_snapshot"](project, request)
                write_json(directory / "runtime-after.json", project_snapshot)
                require(runtime_before == project_snapshot, "isolated runtime identities changed")
                entry["audit_nonce"] = audit_nonce
                entry["theorem"] = expected["theorem"]
                entry.update(accepted=True, axioms=axioms, original_receipt=row["original_receipt"])
            except Exception as error:
                entry["error"] = str(error)
            finally:
                target.unlink(missing_ok=True)
                write_json(directory / "summary.json", entry)
                print(json.dumps(entry), flush=True)
        after = canonical_inputs()
        write_json(RESULTS / "canonical-inputs-after.json", after)
        require(after == before and git(CHECKER, "rev-parse", "HEAD") == phase
                and not git(CHECKER, "status", "--porcelain", "--untracked-files=all"),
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
        print(json.dumps({"phase": outcome.get("stage", "setup"), "event": "finished",
                          "status": outcome["status"], "receipt": outcome.get("receipt")}), flush=True)
        print(json.dumps(outcome), flush=True)


if __name__ == "__main__":
    main()
