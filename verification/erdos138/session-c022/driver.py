"""Check the original E138 four-file packet with pinned, unchanged OMA tools.

Each proof is checked in a one-file local commit whose first parent contains the
already accepted exact reduction. Nothing is pushed. Raw checker output and the
unaltered verdict JSON are retained, including any failure.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
import traceback

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "config.json").read_text())
UTC = datetime.timezone.utc


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("prepare", "check"))
    parser.add_argument("--workspace", required=True, type=Path)
    parser.add_argument("--results", required=True, type=Path)
    parser.add_argument("--formal-template", type=Path,
                        help="Read-only source of the pinned clone and existing package cache.")
    args = parser.parse_args()
    workspace, results = args.workspace.resolve(), args.results.resolve()
    workspace.mkdir(parents=True, exist_ok=True)
    results.mkdir(parents=True, exist_ok=True)
    canonical, formal = workspace / "canonical", workspace / "formal"
    receipt_path = results / "receipt.json"
    harness_hash = digest(Path(__file__).read_bytes())
    config_hash = digest((HERE / "config.json").read_bytes())
    if args.phase == "prepare":
        if receipt_path.exists() or canonical.exists() or formal.exists():
            raise ValueError("Refusing to overwrite a receipt or an existing checker checkout")
        receipt = {
            "schema_version": 1,
            "kind": "current_stock_checker_revalidation",
            "scope": "Local stock acceptance only; no claim of an upstream merge or server acceptance.",
            "session": PINS["session"], "problem": PINS["problem"], "pins": PINS,
            "started_utc": datetime.datetime.now(UTC).isoformat(),
            "harness_sha256": harness_hash, "config_sha256": config_hash,
            "state": "incomplete", "commands": [], "files": [],
        }
    else:
        receipt = json.loads(receipt_path.read_text())
        if (receipt["state"] != "prepared" or receipt["pins"] != PINS
                or receipt["harness_sha256"] != harness_hash
                or receipt["config_sha256"] != config_hash):
            raise ValueError("The exact prepared receipt, driver, and configuration are required")
        if args.formal_template is not None:
            raise ValueError("--formal-template applies only to prepare")
    env = dict(os.environ, OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE="1")

    def checkpoint():
        receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")

    def run(argv, cwd, label, required=True, timeout=600):
        argv = [str(x) for x in argv]
        start = time.monotonic()
        try:
            proc = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=timeout)
            rc, out, err = proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as error:
            rc, out, err = 124, error.stdout or b"", error.stderr or b""
        (results / (label + ".stdout")).write_bytes(out)
        (results / (label + ".stderr")).write_bytes(err)
        receipt["commands"].append({
            "command": argv, "cwd": str(cwd), "exit_code": rc,
            "seconds": round(time.monotonic() - start, 3),
            "stdout": label + ".stdout", "stderr": label + ".stderr",
            "stdout_sha256": digest(out), "stderr_sha256": digest(err),
        })
        checkpoint()
        print(label, "exit", rc, flush=True)
        if required and rc:
            raise RuntimeError(label + " exited " + str(rc))
        return rc, out

    def git(directory, argv, label, required=True):
        return run(["git", "-C", directory, *argv], workspace, label, required)

    def textgit(directory, argv, label):
        return git(directory, argv, label)[1].decode().strip()

    def assert_source(raw, binding):
        if (len(raw) != binding["bytes"] or digest(raw) != binding["sha256"]
                or blob(raw) != binding["blob"]):
            raise ValueError("Original source binding changed: " + binding["path"])

    def trusted_snapshot():
        return {
            path.relative_to(canonical).as_posix(): {
                "bytes": path.stat().st_size, "git_blob": blob(path.read_bytes()),
                "sha256": digest(path.read_bytes())
            }
            for directory in ("tools", "data")
            for path in sorted((canonical / directory).rglob("*")) if path.is_file()
        }

    def verify_packages(label):
        manifest = json.loads((formal / "lake-manifest.json").read_text())
        packages = []
        for number, package in enumerate(manifest["packages"], 1):
            folder = formal / ".lake/packages" / package["name"]
            revision = textgit(folder, ["rev-parse", "HEAD"], label + "-pin-" + str(number))
            if revision != package["rev"]:
                raise ValueError("Dependency revision mismatch: " + package["name"])
            if textgit(folder, ["diff", "--name-only", "HEAD", "--"],
                       label + "-integrity-" + str(number)):
                raise ValueError("Dependency source changed: " + package["name"])
            packages.append({"name": package["name"], "revision": revision,
                             "real_path": str(folder.resolve())})
        if next(p["revision"] for p in packages if p["name"] == "mathlib") != PINS["mathlib"]:
            raise ValueError("Mathlib pin mismatch")
        return packages

    def verify_verdict(verdict, binding):
        if not verdict:
            raise ValueError("The stock checker produced no verdict")
        expected = {key: binding[key] for key in ("file", "type", "theorem", "target", "imports")
                    if key in binding}
        expected["file"] = binding["path"]
        expected.update(verdict="accepted", ok=True, errors=[],
                        reason=PINS["acceptance_reason"])
        for key, value in expected.items():
            if verdict.get(key) != value:
                raise ValueError("Unexpected stock verdict field " + key + " for " + binding["path"])
        if binding["type"] == "reduction" and len(verdict.get("hypotheses", [])) != binding["hypotheses"]:
            raise ValueError("The reduction does not have the exact four hypotheses")
        if "OMA guard: ok" not in verdict.get("log", ""):
            raise ValueError("The stock verdict did not retain its statement-guard confirmation")

    try:
        if len(PINS["files"]) != 4 or [item["type"] for item in PINS["files"]] != [
                "reduction", "step", "step", "step"]:
            raise ValueError("Expected the reducer followed by H1, H3, and H4")
        if env.get("OMA_NO_LOCAL_CHECKS", "0") != "0":
            raise RuntimeError("The runner disables local checks")
        if any(env.get(name) for name in
               ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "LEAN_PATH", "LEAN_SYSROOT")):
            raise RuntimeError("Unexpected inherited compiler or template override")
        if args.phase == "prepare":
            run(["git", "init", canonical], workspace, "canonical-init")
            git(canonical, ["remote", "add", "origin",
                            "https://github.com/lefttosolve2/open-math-agents.git"], "canonical-origin")
            git(canonical, ["config", "remote.origin.promisor", "true"], "origin-promisor")
            git(canonical, ["config", "remote.origin.partialclonefilter", "blob:none"], "origin-filter")
            git(canonical, ["sparse-checkout", "init", "--no-cone"], "canonical-sparse-init")
            git(canonical, ["sparse-checkout", "set", "--no-cone", "/tools/", "/data/"],
                "canonical-sparse-paths")
            git(canonical, ["fetch", "--no-tags", "--filter=blob:none", "--depth=1",
                            "origin", PINS["upstream"]], "fetch-pinned-upstream")
            git(canonical, ["checkout", "--detach", PINS["upstream"]], "checkout-pinned-upstream")
            base = textgit(canonical, ["rev-parse", "HEAD"], "base-sha")
            if base != PINS["upstream"]:
                raise ValueError("Upstream pin mismatch")
            receipt["upstream_base"] = base
            receipt["upstream_tree"] = textgit(canonical, ["rev-parse", "HEAD^{tree}"], "base-tree")
            git(canonical, ["ls-tree", "-r", base, "--", "tools", "data"], "canonical-checker-tree")
            for path, expected_blob in PINS["trusted_blobs"].items():
                if blob((canonical / path).read_bytes()) != expected_blob:
                    raise ValueError("Current trusted checker pin changed: " + path)
            catalog = json.loads((canonical / "data/catalog.json").read_text())
            if catalog["meta"]["upstreamCommit"] != PINS["formal"]:
                raise ValueError("The pinned catalogue changed FormalConjectures")

            git(canonical, ["remote", "add", "candidate",
                            "https://github.com/tharunekam/open-math-agents.git"], "candidate-remote")
            git(canonical, ["config", "remote.candidate.promisor", "true"], "candidate-promisor")
            git(canonical, ["config", "remote.candidate.partialclonefilter", "blob:none"], "candidate-filter")
            git(canonical, ["fetch", "--no-tags", "--filter=blob:none", "--depth=1",
                            "candidate", PINS["candidate"]], "fetch-immutable-candidate")
            candidate_tree = textgit(canonical, ["rev-parse", PINS["candidate"] + "^{tree}"], "candidate-tree")
            if candidate_tree != PINS["candidate_tree"]:
                raise ValueError("Candidate tree mismatch")
            receipt["candidate_tree"] = candidate_tree
            for number, binding in enumerate(PINS["files"], 1):
                path = binding["path"]
                raw = git(canonical, ["show", PINS["candidate"] + ":" + path],
                          "candidate-source-" + str(number))[1]
                assert_source(raw, binding)
                if textgit(canonical, ["ls-tree", "--name-only", base, "--", path],
                           "target-absent-" + str(number)):
                    raise ValueError("A submitted target already exists on pinned current main: " + path)
                saved = results / "sources" / path
                saved.parent.mkdir(parents=True, exist_ok=True)
                saved.write_bytes(raw)
                receipt["files"].append(dict(binding, state="not_run"))
            prerequisite = PINS["files"][0]["prerequisite"]
            current_raw = git(canonical, ["show", base + ":" + prerequisite["path"]],
                              "current-root-prerequisite")[1]
            candidate_raw = git(canonical, ["show", PINS["candidate"] + ":" + prerequisite["path"]],
                                "candidate-root-prerequisite")[1]
            if current_raw != candidate_raw or blob(current_raw) != prerequisite["blob"]:
                raise ValueError("The canonical R2 prerequisite changed")
            saved = results / "canonical-prerequisites" / prerequisite["path"]
            saved.parent.mkdir(parents=True, exist_ok=True)
            saved.write_bytes(current_raw)
            receipt["canonical_prerequisite"] = dict(prerequisite, bytes=len(current_raw),
                                                       sha256=digest(current_raw))
            trusted = trusted_snapshot()
            (results / "trusted-inputs.json").write_text(json.dumps(trusted, indent=2) + "\n")
            receipt["trusted_inputs_sha256"] = digest((results / "trusted-inputs.json").read_bytes())

            if args.formal_template is not None:
                template = args.formal_template.resolve()
                if textgit(template, ["rev-parse", "HEAD"], "template-pin") != PINS["formal"]:
                    raise ValueError("The available FormalConjectures cache has the wrong revision")
                if textgit(template, ["diff", "--name-only", "HEAD", "--"], "template-integrity"):
                    raise ValueError("The available FormalConjectures template has edited sources")
                run(["git", "clone", "--shared", "--no-checkout", "--no-tags", template, formal],
                    workspace, "formal-local-clone")
                git(formal, ["checkout", "--detach", PINS["formal"]], "checkout-formal")
                (formal / ".lake").mkdir()
                (formal / ".lake/packages").symlink_to(template / ".lake/packages", target_is_directory=True)
                receipt["package_cache"] = {
                    "mode": "reuse_existing_pinned_packages",
                    "path": str((template / ".lake/packages").resolve()),
                    "formal_clone_source": str(template),
                    "note": "FormalConjectures and staged libraries are private; dependency cache is shared.",
                }
            else:
                run(["git", "init", formal], workspace, "formal-init")
                git(formal, ["remote", "add", "origin",
                             "https://github.com/google-deepmind/formal-conjectures.git"], "formal-origin")
                git(formal, ["fetch", "--no-tags", "--depth=1", "origin", PINS["formal"]], "fetch-formal")
                git(formal, ["checkout", "--detach", PINS["formal"]], "checkout-formal")
                receipt["package_cache"] = {"mode": "download_pinned_cache"}
            if (formal / "lean-toolchain").read_text().strip() != PINS["toolchain"]:
                raise ValueError("Unexpected Lean toolchain")
            receipt["state"] = "prepared"
        else:
            version = run(["lean", "--version"], formal, "lean-version")[1].decode().strip()
            receipt["lean_version"] = version
            if "version 4.33.1" not in version or PINS["kernel"] not in version:
                raise ValueError("Unexpected Lean version or compiler commit")
            receipt["compiler_environment"] = {
                "lean_command": shutil.which("lean", path=env.get("PATH")),
                "lake_command": shutil.which("lake", path=env.get("PATH")),
                "OMA_FC": env["OMA_FC"], "OMA_CHECK_GIT_SOURCE": env["OMA_CHECK_GIT_SOURCE"],
            }
            if textgit(formal, ["rev-parse", "HEAD"], "formal-pin") != PINS["formal"]:
                raise ValueError("FormalConjectures revision changed")
            if receipt["package_cache"]["mode"] == "download_pinned_cache":
                run(["lake", "exe", "cache", "get"], formal, "mathlib-cache", timeout=1800)
            receipt["packages"] = verify_packages("packages-before")
            lake_version = run(["lake", "env", "lean", "--version"], formal, "lake-lean-version")[1].decode().strip()
            if lake_version != version:
                raise ValueError("Lake resolves a different Lean compiler")
            trusted = json.loads((results / "trusted-inputs.json").read_text())
            if digest((results / "trusted-inputs.json").read_bytes()) != receipt["trusted_inputs_sha256"]:
                raise ValueError("Trusted-input manifest changed")
            if trusted_snapshot() != trusted:
                raise ValueError("Trusted checker inputs changed before checking")
            base = PINS["upstream"]
            accepted_reducer = None
            failures = []
            for number, binding in enumerate(receipt["files"], 1):
                label = str(number)
                path = binding["path"]
                parent = base if number == 1 else accepted_reducer
                if parent is None:
                    raise ValueError("The original reduction must be accepted before any child proof")
                git(canonical, ["checkout", "--detach", parent], "checkout-parent-" + label)
                raw = (results / "sources" / path).read_bytes()
                assert_source(raw, binding)
                target = canonical / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(raw)
                git(canonical, ["add", "--sparse", "--", path], "stage-submission-" + label)
                message = ("[problem-" + PINS["problem"] + "][session-" + PINS["session"] + "] "
                           "checkpoint: exact local stock-check overlay " + label + " | remaining sorrys: 0")
                git(canonical, ["-c", "user.name=Swarm verification", "-c",
                                "user.email=87104995+tharunekam@users.noreply.github.com",
                                "commit", "-m", message], "local-overlay-" + label)
                head = textgit(canonical, ["rev-parse", "HEAD"], "overlay-head-" + label)
                if textgit(canonical, ["rev-parse", "HEAD^1"], "overlay-parent-" + label) != parent:
                    raise ValueError("Stock prerequisite staging would use the wrong parent")
                if textgit(canonical, ["diff", "--name-status", "--no-renames", parent, head],
                           "overlay-diff-" + label) != "A\t" + path:
                    raise ValueError("The local checker commit changed more than its one exact file")
                if textgit(canonical, ["rev-parse", "HEAD:" + path], "overlay-blob-" + label) != binding["blob"]:
                    raise ValueError("The local checker commit has different submission bytes")
                prerequisite = binding["prerequisite"]
                parent_blob = textgit(canonical, ["rev-parse", "HEAD^1:" + prerequisite["path"]],
                                      "prerequisite-parent-blob-" + label)
                if parent_blob != prerequisite["blob"]:
                    raise ValueError("The first parent lacks the exact accepted prerequisite")
                binding.update(state="checking", check_commit=head, check_parent=parent,
                               prerequisite_parent_blob=parent_blob)
                checkpoint()
                run(["python3", "-I", "tools/proof_checkout.py", path], canonical,
                    "stage-prerequisites-" + label)
                if blob((canonical / prerequisite["path"]).read_bytes()) != prerequisite["blob"]:
                    raise ValueError("Official prerequisite checkout supplied different bytes")
                assert_source((canonical / path).read_bytes(), binding)
                if trusted_snapshot() != trusted:
                    raise ValueError("Trusted checker inputs changed before a stock check")
                verdict_path = results / ("verdict-" + label + ".json")
                rc, _ = run(["bash", "tools/check.sh", path, verdict_path], canonical,
                            "stock-" + label, required=False, timeout=3300)
                verdict = json.loads(verdict_path.read_text()) if verdict_path.exists() else None
                binding.update(checker_exit_code=rc, verdict=verdict,
                               verdict_file=verdict_path.name,
                               verdict_sha256=digest(verdict_path.read_bytes()) if verdict_path.exists() else None)
                assert_source((canonical / path).read_bytes(), binding)
                if blob((canonical / prerequisite["path"]).read_bytes()) != prerequisite["blob"]:
                    raise ValueError("The prerequisite changed during checking")
                if trusted_snapshot() != trusted:
                    raise ValueError("Trusted checker inputs changed during checking")
                imported_source = formal / (binding["imports"].replace(".", "/") + ".lean")
                if not imported_source.exists() or blob(imported_source.read_bytes()) != prerequisite["blob"]:
                    raise ValueError("The compiled import was not the pinned prerequisite")
                binding["staged_import_blob"] = blob(imported_source.read_bytes())
                try:
                    if rc:
                        raise ValueError("Stock checker exit code " + str(rc))
                    verify_verdict(verdict, binding)
                except ValueError as error:
                    binding.update(state="failed", failure=str(error))
                    failures.append({"path": path, "failure": str(error)})
                    checkpoint()
                    if number == 1:
                        raise RuntimeError("The exact reduction did not pass the current stock checker")
                else:
                    binding["state"] = "accepted"
                    if number == 1:
                        accepted_reducer = head
                        receipt["accepted_reduction_commit"] = head
                    checkpoint()
            receipt["packages_after"] = verify_packages("packages-after")
            if receipt["packages_after"] != receipt["packages"]:
                raise ValueError("The dependency revisions or source paths changed during checking")
            if textgit(formal, ["diff", "--name-only", "HEAD", "--", ".",
                                ":(exclude)lakefile.toml"], "formal-source-integrity"):
                raise ValueError("Pinned FormalConjectures sources changed")
            git(formal, ["diff", "HEAD", "--", "lakefile.toml"], "official-library-configuration")
            if failures:
                raise RuntimeError("Some child proofs failed the current stock checker: " + repr(failures))
            receipt["state"] = "accepted"
    except Exception as error:
        receipt["state"] = "failed"
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        (results / "failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        if args.phase == "check":
            library_inputs = {}
            for library in ("OMAReductions", "OMAStatements"):
                for path in sorted((formal / library).rglob("*.lean")):
                    rel = path.relative_to(formal).as_posix()
                    raw = path.read_bytes()
                    saved = results / "staged-library-sources" / rel
                    saved.parent.mkdir(parents=True, exist_ok=True)
                    saved.write_bytes(raw)
                    library_inputs[rel] = {"bytes": len(raw), "git_blob": blob(raw),
                                           "sha256": digest(raw)}
            (results / "staged-library-inputs.json").write_text(json.dumps(library_inputs, indent=2) + "\n")
        receipt["updated_utc"] = datetime.datetime.now(UTC).isoformat()
        checkpoint()


if __name__ == "__main__":
    main()
