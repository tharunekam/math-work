#!/usr/bin/env python3
"""Check one immutable proof with the unmodified canonical OMA checker.

The request selects source identities, never a command or acceptance policy.
Only a real accepted official verdict can set official_checked. A successful
kernel check is not a claim that the parent problem or an upstream PR is done.
"""
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import zipfile


FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
INSTALLER_SHA256 = "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53"
PACKAGES = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
}
TRUSTED_PATHS = (
    "tools/check.sh", "tools/lint.py", "tools/oma_stage.lean", "tools/oma_audit.lean",
    "tools/proof_checkout.py", "tools/large_proofs.txt", "data/catalog.json",
    "data/extra.json", "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SOURCE_PATH = re.compile(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean\Z")
TARGET = re.compile(r"[A-Za-z0-9_.'-]+\Z")
SHA1 = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def relative(root, name):
    p = Path(name)
    require(name and not p.is_absolute() and ".." not in p.parts, "unsafe relative path")
    result = root / p
    require(result.resolve().is_relative_to(root.resolve()), "path escapes its packet")
    require(not result.is_symlink(), "symlink input is forbidden")
    return result


def identity(path, name=None):
    require(path.is_file() and not path.is_symlink(), "missing regular file: " + str(path))
    data = path.read_bytes()
    return {"path": name or path.name, "bytes": len(data), "sha256": sha256(data), "git_blob": blob_sha(data)}


def request_at(packet):
    request = json.loads((packet / "request.json").read_text(encoding="utf-8"))
    require(request.get("schema_version") == 1, "unsupported request schema")
    require(SHA1.fullmatch(request["checker_commit"]) is not None, "checker commit must be immutable")
    for name in ("submission_commit", "submission_parent", "submission_tree"):
        require(SHA1.fullmatch(request[name]) is not None, "immutable submission identity missing: " + name)
    require(request["submission_parent"] == request["checker_commit"], "submission must descend directly from canonical checker pin")
    require(request["formal_commit"] == FORMAL_COMMIT, "runtime change requires runner review")
    require(TARGET.fullmatch(request["target_id"]) is not None, "invalid target ID")
    proof_path = "proofs/" + request["target_id"] + ".lean"
    expected = request["expected_lint"]
    for key in ("file", "type", "problem", "theorem", "target", "imports", "prerequisite"):
        require(key in expected, "expected lint omits " + key)
    require(expected["file"] == proof_path and expected["problem"] == request["target_id"], "target identity mismatch")
    require(expected["type"] in {"proof", "step"}, "only complete proofs of an exact target are accepted")
    require(expected["theorem"] in {"OMA.solution", "OMA.disproof"}, "invalid theorem identity")
    require(SHA256.fullmatch(request["proof_sha256"]) is not None, "invalid proof digest")
    proof = relative(packet, request["proof_input"])
    actual = identity(proof, proof_path)
    require(actual["sha256"] == request["proof_sha256"], "proof digest differs from request")
    require(actual["bytes"] <= 524288, "proof exceeds 512 KiB")
    proof.read_text(encoding="utf-8")
    prerequisites = request["prerequisites"]
    require(len(prerequisites) == len({p["path"] for p in prerequisites}), "duplicate prerequisite")
    for item in prerequisites:
        require(SOURCE_PATH.fullmatch(item["path"]) is not None and not item["path"].startswith("proofs/"), "invalid prerequisite")
        require(SHA1.fullmatch(item["git_blob"]) is not None, "invalid prerequisite blob")
    require(sha256((packet / "elan-init.sh").read_bytes()) == INSTALLER_SHA256, "installer digest mismatch")
    return request


def tree_entry(repo, path):
    raw = git(repo, "ls-tree", "HEAD", "--", path)
    if not raw:
        return None
    mode, kind, rest = raw.split(" ", 2)
    blob, name = rest.split("\t", 1)
    require(name == path and kind == "blob" and mode in {"100644", "100755"}, "not a canonical regular file: " + path)
    return blob


def canonical_identity(repo, path):
    record = identity(repo / path, path)
    require(tree_entry(repo, path) == record["git_blob"], "canonical file bytes changed: " + path)
    return record


def stage_inputs(checker, packet, request, results):
    proof_path = request["expected_lint"]["file"]
    require(tree_entry(checker, proof_path) == request["proof_git_blob"], "committed submission proof blob differs")
    committed_proof = subprocess.check_output(["git", "-C", str(checker), "show", "HEAD:" + proof_path])
    require(sha256(committed_proof) == request["proof_sha256"] and
            committed_proof == relative(packet, request["proof_input"]).read_bytes(),
            "exact submission commit proof differs from reviewed bytes")
    # This canonical helper only calculates the direct lint prerequisite paths.
    names = subprocess.check_output([sys.executable, "-I", "tools/proof_checkout.py", "--prerequisites", proof_path], cwd=checker, text=True).splitlines()
    actual = {}
    for name in names:
        require(SOURCE_PATH.fullmatch(name) is not None, "unexpected canonical prerequisite path")
        blob = tree_entry(checker, name)
        if blob is not None:
            actual[name] = blob
    expected = {p["path"]: p["git_blob"] for p in request["prerequisites"]}
    require(actual == expected, "canonical lint prerequisites differ from request")
    for name, blob in actual.items():
        data = subprocess.check_output(["git", "-C", str(checker), "show", "HEAD:" + name])
        require(blob_sha(data) == blob, "git returned inconsistent prerequisite bytes")
        destination = checker / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        archived = results / "canonical-inputs" / name
        archived.parent.mkdir(parents=True, exist_ok=True)
        archived.write_bytes(data)
    destination = checker / proof_path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(committed_proof)
    shutil.copyfile(destination, results / "proof.lean")
    write_json(results / "source-inputs.json", [identity(destination, proof_path)] + [canonical_identity(checker, p) for p in sorted(actual)])


def clean_submission_tree(checker, packet, request, results):
    # Verify the actual committed fork tree, with no generated or staged addition.
    path = request["expected_lint"]["file"]
    branch = "batch/erdos1052-force383-w20"
    head = git(checker, "rev-parse", "HEAD")
    parent = git(checker, "rev-parse", "HEAD^")
    require(head == request["submission_commit"], "wrong exact submission commit")
    require(parent == request["submission_parent"] == request["checker_commit"], "wrong canonical submission parent")
    require(git(checker, "symbolic-ref", "--short", "HEAD") == branch, "wrong submission checkout")
    require(git(checker, "diff-tree", "--no-commit-id", "--name-status", "-r", "--no-renames", parent, head) == "A\t" + path,
            "committed submission must add only the requested proof")
    require(git(checker, "diff", "--cached", "--name-only", "HEAD") == "", "submission index differs from exact commit")
    require(git(checker, "diff", "--name-only", "HEAD", "--") == "", "tracked working files differ from exact commit")
    tree = git(checker, "write-tree")
    require(tree == request["submission_tree"] == git(checker, "rev-parse", "HEAD^{tree}"), "wrong exact submission tree")
    blob = git(checker, "rev-parse", tree + ":" + path)
    require(blob == request["proof_git_blob"] == blob_sha(relative(packet, request["proof_input"]).read_bytes()),
            "wrong committed proof blob")
    record = {"branch": branch, "commit": head, "parent": parent,
              "base_tree": git(checker, "rev-parse", parent + "^{tree}"),
              "tree": tree, "only_change": {"path": path, "status": "A", "blob": blob},
              "proof_sha256": request["proof_sha256"], "checked_actual_fork_commit": True}
    write_json(results / "clean-submission-tree.json", record)
    return record

def invoke(argv, cwd, results, label, env, timeout):
    start = time.monotonic()
    started = utc()
    with (results / (label + ".stdout.log")).open("wb") as out, (results / (label + ".stderr.log")).open("wb") as err:
        invoked = list(argv)
        scope_unit = None
        if label == "official-check":
            # Upstream tools/batch_check.sh applies this system-manager scope
            # when available. Keep the exact checker, defaults, and time limits.
            cap = ["sudo", "-n", "systemd-run", "--quiet", "--scope", "-p", "MemoryMax=6G",
                   "-p", "MemorySwapMax=0", "--uid=" + str(os.getuid()), "--gid=" + str(os.getgid()), "--"]
            probe = subprocess.run(cap + ["/usr/bin/true"], cwd=cwd, capture_output=True, text=True,
                                   timeout=20) if shutil.which("systemd-run") and shutil.which("sudo") else None
            used = probe is not None and probe.returncode == 0
            require(used, "the original successful 6 GiB / no-swap production scope is required")
            if used:
                scope_unit = "w20-proof-" + str(os.getpid()) + ".scope"
                cap = cap[:3] + ["--unit=" + scope_unit] + cap[3:]
                # sudo's scrubbed PATH and HOME are not suitable for the non-root Lean installation.
                # Forward only the named compiler/checkout environment, no credentials or thread settings.
                names = ("PATH", "HOME", "LANG", "LC_ALL", "ELAN_HOME", "OMA_FC", "OMA_CHECK_GIT_SOURCE")
                invoked = cap + ["/usr/bin/env", "-i"] + [name + "=" + env[name] for name in names if name in env] + argv
            write_json(results / "official-resource-scope.json", {"systemd_scope_applied":used,
                       "memory_max":"6G" if used else None,"memory_swap_max":0 if used else None,
                       "checker_argv":argv,"outer_argv":invoked,"probe_exit":probe.returncode if probe else None})
            print("W20_OFFICIAL_CHECK_STARTED " + json.dumps({"systemd_scope_applied":used,
                  "checker_argv":argv,"started_at":started}), flush=True)
        process = subprocess.Popen(invoked, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True)
        timed_out = False
        try:
            if label == "official-check":
                spec = importlib.util.spec_from_file_location("w20_resource_observer", Path(__file__).with_name("resource_scope.py"))
                observer = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(observer)
                rc = observer.wait_check(process, timeout, results, label, scope_unit, start)
                if scope_unit:
                    try:
                        journal = subprocess.run(["journalctl", "--no-pager", "-o", "cat", "-n", "40", "-u", scope_unit],
                                                 text=True, capture_output=True, timeout=10)
                        lines = [line[:500] for line in journal.stdout.splitlines() if re.search("memory|killed|timeout|signal|result|fail|tasks", line, re.I)]
                        write_json(results / "official-scope-end.json", {"unit":scope_unit,"journal_exit":journal.returncode,"messages":lines})
                    except (OSError, subprocess.TimeoutExpired) as journal_error:
                        write_json(results / "official-scope-end.json", {"unit":scope_unit,"unavailable":str(journal_error)})
            else:
                rc = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            rc = 124
    write_json(results / (label + ".invocation.json"), {"argv": argv, "cwd": str(cwd), "started_at": started,
               "finished_at": utc(), "exit_code": rc, "timed_out": timed_out, "elapsed_seconds": round(time.monotonic() - start, 3)})
    return rc


def inspect_lint(value, expected):
    require(value.get("ok") is True and value.get("errors") == [], "official lint did not pass")
    for key, want in expected.items():
        require(value.get(key) == want, "lint identity differs: " + key)
    for key in ("skipAxiomsOf", "placeholders", "hypotheses", "needsReduction", "decl"):
        require(value.get(key) == expected.get(key), "unchecked lint obligation: " + key)


def runtime_snapshot(formal):
    require(git(formal, "rev-parse", "HEAD") == FORMAL_COMMIT, "Formal Conjectures commit changed")
    require((formal / "lean-toolchain").read_text().strip() == LEAN_TOOLCHAIN, "Lean toolchain differs")
    data = (formal / "lake-manifest.json").read_bytes()
    require(sha256(data) == MANIFEST_SHA256, "dependency manifest changed")
    actual = {p["name"]: p["rev"] for p in json.loads(data)["packages"]}
    require(actual == PACKAGES, "dependency package pins differ")
    for name, revision in PACKAGES.items():
        repo = formal / ".lake/packages" / name
        require(git(repo, "rev-parse", "HEAD") == revision, "installed dependency revision differs: " + name)
        require(not git(repo, "diff", "--name-only", "HEAD", "--"), "tracked dependency source modified: " + name)
    changed = git(formal, "diff", "--name-only", "HEAD", "--").splitlines()
    require(set(changed) <= {"lakefile.toml"}, "unexpected Formal Conjectures source modification")
    return {"formal_commit": FORMAL_COMMIT, "lake_manifest_sha256": MANIFEST_SHA256, "packages": actual}


def staged_modules(checker, formal, results):
    names = git(checker, "ls-tree", "-r", "--name-only", "HEAD", "--", "reductions", "statements").splitlines()
    mapping = {}
    for name in names:
        if name.endswith(".lean"):
            library, prefix = ("OMAReductions", "R_") if name.startswith("reductions/") else ("OMAStatements", "S_")
            module = library + "/" + prefix + re.sub(r"[^A-Za-z0-9]", "_", Path(name).stem) + ".lean"
            mapping.setdefault(module, []).append(name)
    records = []
    for library in ("OMAReductions", "OMAStatements"):
        for p in sorted((formal / library).glob("*.lean")):
            module = p.relative_to(formal).as_posix()
            sources = mapping.get(module, [])
            require(len(sources) == 1, "staged module has ambiguous canonical origin: " + module)
            source = sources[0]
            record = identity(p, source)
            require(record["git_blob"] == tree_entry(checker, source), "staged prerequisite differs from canonical source")
            record["module_path"] = module
            records.append(record)
            archive = results / "canonical-inputs" / source
            archive.parent.mkdir(parents=True, exist_ok=True)
            archive.write_bytes(p.read_bytes())
    return records


def audited_axioms(verdict, theorem):
    marks = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", verdict.get("log", "")))
    require(bool(marks), "official verdict omits nonce-bound final audit")
    audit = verdict["log"][marks[-1].end():].strip()
    name = re.escape("'" + theorem + "'")
    reports = re.findall(name + r" (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])", audit)
    require(len(reports) == 1, "missing or ambiguous final axiom report")
    if re.fullmatch(name + r" does not depend on any axioms", reports[0]):
        return []
    match = re.fullmatch(name + r" depends on axioms: \[([^\]]*)\]", reports[0], re.S)
    axioms = {part.strip() for part in match.group(1).split(",") if part.strip()}
    require(axioms <= ALLOWED_AXIOMS, "forbidden final axioms")
    return sorted(axioms)


def run(args):
    packet, checker, formal, results = [p.resolve() for p in (args.packet, args.checker, args.formal, args.results)]
    canonical = args.canonical.resolve()
    results.mkdir(parents=True, exist_ok=True)
    outcome = {"schema_version": 1, "status": "infrastructure_fault", "official_checked": False,
               "upstream_merged": False, "started_at": utc(), "github_sha": os.environ.get("GITHUB_SHA"),
               "github_run_id": os.environ.get("GITHUB_RUN_ID"), "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    try:
        request = request_at(packet)
        outcome.update(target_id=request["target_id"], proof_sha256=request["proof_sha256"],
                       checker_commit=request["checker_commit"], formal_commit=FORMAL_COMMIT)
        require(git(canonical, "rev-parse", "HEAD") == request["checker_commit"], "wrong canonical checker checkout")
        require(git(checker, "rev-parse", "HEAD") == request["submission_commit"], "wrong committed submission checkout")
        outcome["submission_commit"] = request["submission_commit"]
        evidence_head = git(packet, "rev-parse", "HEAD")
        require(evidence_head == os.environ.get("GITHUB_SHA", evidence_head), "wrong evidence checkout")
        outcome["evidence_commit"] = evidence_head
        for name in ("request.json", "driver.py", "resource_scope.py"):
            shutil.copyfile(packet / name, results / name)
        require(not git(formal, "diff", "--name-only", "HEAD", "--"), "Formal Conjectures starts modified")
        require(git(formal, "rev-parse", "HEAD") == FORMAL_COMMIT, "wrong runtime checkout")
        require(json.loads((checker / "data/catalog.json").read_text())["meta"]["upstreamCommit"] == FORMAL_COMMIT, "canonical catalog requires a new runtime; review runner pins")
        before = [canonical_identity(checker, p) for p in TRUSTED_PATHS]
        trusted = [canonical_identity(canonical, p) for p in TRUSTED_PATHS]
        require(before == trusted, "fork checker bytes differ from independently checked-out canonical checker")
        write_json(results / "canonical-checker-inputs.json", trusted)
        write_json(results / "checker-before.json", before)
        # Switching a sparse checkout reapplies skip-worktree. Switch before
        # materializing canonical reductions, then check each file remains on disk.
        git(checker, "switch", "-c", "batch/erdos1052-force383-w20", request["submission_commit"])
        stage_inputs(checker, packet, request, results)
        clean_tree = clean_submission_tree(checker, packet, request, results)
        for item in request["prerequisites"]:
            require(canonical_identity(checker, item["path"])["git_blob"] == item["git_blob"],
                    "canonical prerequisite missing in clean checkout: " + item["path"])
        env = {k: v for k, v in os.environ.items() if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_")) and k not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        env.update(OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE="1")
        write_json(results / "checker-environment.json", {"OMA_FC": str(formal), "OMA_CHECK_GIT_SOURCE": "1", "other_OMA_variables": [], "python_version": sys.version})
        lint_rc = invoke(["python3", "-I", "tools/lint.py", request["expected_lint"]["file"], "data/catalog.json"], checker, results, "lint", env, 90)
        if lint_rc != 0:
            outcome["status"] = "lint_rejected"
        require(lint_rc == 0, "official lint rejected source; read lint.stdout.log")
        inspect_lint(json.loads((results / "lint.stdout.log").read_text()), request["expected_lint"])
        require(sha256((formal / "lake-manifest.json").read_bytes()) == MANIFEST_SHA256, "manifest differs before cache acquisition")
        require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0, "dependency cache acquisition failed")
        # Production's required lean-mnt-v1 cache is built in its own bootstrap
        # job from precisely these two public Formal Conjectures targets.
        # Reproduce that required cache only. No optional problem overlay,
        # OMA reduction/statement, or submitted source is precompiled here.
        bases = ["FormalConjecturesUtil", "FormalConjecturesForMathlib"]
        require(git(formal, "rev-parse", "HEAD") == FORMAL_COMMIT, "wrong base-cache checkout")
        for name in ("OMAReductions", "OMAStatements"):
            require(not (formal/name).exists() and not (formal/".lake/build/lib/lean"/name).exists(),
                    "canonical submission or reduction material exists before base warming: "+name)
        warm_workflow = subprocess.check_output(["git", "-C", str(checker), "show", "HEAD:.github/workflows/warm-lean-cache.yml"])
        warm_blob = tree_entry(checker, ".github/workflows/warm-lean-cache.yml")
        require(blob_sha(warm_workflow) == warm_blob and b"FormalConjecturesUtil FormalConjecturesForMathlib" in warm_workflow,
                "production cache policy does not match the two verified bootstrap targets")
        (results/"production-warm-policy.yml").write_bytes(warm_workflow)
        require(invoke(["lake", "build", *bases], formal, results, "production-base-build", env, 1800) == 0,
                "trusted production base-cache build failed")
        require(invoke(["lake", "build", "--no-build", *bases], formal, results, "production-base-no-build", env, 120) == 0,
                "trusted production bases are not fully materialized")
        for name in ("OMAReductions", "OMAStatements"):
            require(not (formal/name).exists() and not (formal/".lake/build/lib/lean"/name).exists(),
                    "the baseline build unexpectedly included an OMA module: "+name)
        write_json(results/"production-base-policy.json", {"upstream_workflow_blob":warm_blob,
                   "formal_commit":FORMAL_COMMIT, "required_public_modules":bases,
                   "optional_problem_overlay":False, "oma_reductions_prebuilt":False, "proof_prebuilt":False})
        runtime_before = runtime_snapshot(formal)
        write_json(results / "runtime-before.json", runtime_before)
        require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0, "Lean version failed")
        version = (results / "lean-version.stdout.log").read_text()
        require("version 4.33.1" in version and LEAN_COMMIT[:8] in version, "Lean compiler identity differs")
        outcome["lean_version"] = version.strip()
        require(invoke(["elan", "which", "lean"], formal, results, "lean-location", env, 60) == 0, "compiler location failed")
        compiler = Path((results / "lean-location.stdout.log").read_text().strip())
        write_json(results / "compiler.json", {"path": str(compiler), "sha256": sha256(compiler.read_bytes()), "version": version.strip()})
        rc = invoke(["bash", "tools/check.sh", request["expected_lint"]["file"], str(results / "verdict.json")], checker, results, "official-check", env, 3150)
        outcome["official_checker_exit_code"] = rc
        verdict = json.loads((results / "verdict.json").read_text())
        outcome["official_verdict"] = verdict.get("verdict")
        outcome["verdict_sha256"] = sha256((results / "verdict.json").read_bytes())
        outcome["status"] = {"rejected": "checker_rejected", "fault": "checker_fault"}.get(verdict.get("verdict"), "infrastructure_fault")
        after = [canonical_identity(checker, p) for p in TRUSTED_PATHS]
        require(before == after, "canonical checker inputs changed during execution")
        write_json(results / "checker-after.json", after)
        require(identity(checker / request["expected_lint"]["file"])["sha256"] == request["proof_sha256"], "proof changed during execution")
        write_json(results / "canonical-staged-modules.json", staged_modules(checker, formal, results))
        runtime_after = runtime_snapshot(formal)
        require(runtime_before == runtime_after, "runtime changed during execution")
        write_json(results / "runtime-after.json", runtime_after)
        (results / "official-lakefile.diff").write_text(git(formal, "diff", "HEAD", "--", "lakefile.toml") + "\n")
        inspect_lint(verdict, request["expected_lint"])
        require(rc == 0 and verdict.get("verdict") == "accepted", "official checker did not accept")
        require(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound", "unexpected official acceptance reason")
        outcome["axioms"] = audited_axioms(verdict, request["expected_lint"]["theorem"])
        require(git(checker, "symbolic-ref", "--short", "HEAD") == clean_tree["branch"] and
                git(checker, "rev-parse", "HEAD") == request["submission_commit"] and
                git(checker, "write-tree") == clean_tree["tree"] and
                git(checker, "diff", "--name-only", "--") == "" and
                sha256((checker/request["expected_lint"]["file"]).read_bytes()) == request["proof_sha256"],
                "submitted source or indexed tree changed during check")
        outcome["clean_submission_tree"] = clean_tree
        outcome.update(status="official_checked", official_checked=True)
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        outcome["finished_at"] = utc()
        write_json(results / "result.json", outcome)
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["official_checked"] else 1


def archive(results, output):
    results.mkdir(parents=True, exist_ok=True)
    records = [identity(p, p.relative_to(results).as_posix()) for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
    (results / "SHA256SUMS").write_text("".join(r["sha256"] + "  " + r["path"] + "\n" for r in records))
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(results.rglob("*")):
            if p.is_file():
                require(not p.is_symlink(), "receipt contains a symlink")
                z.write(p, p.relative_to(results).as_posix())
    data = output.read_bytes()
    encoded = base64.b64encode(data).decode("ascii")
    size = 12000
    chunks = [encoded[i:i + size] for i in range(0, len(encoded), size)]
    print("W20_RECEIPT_HEADER " + json.dumps({"format": "zip-base64", "bytes": len(data), "sha256": sha256(data), "chunks": len(chunks), "github_sha": os.environ.get("GITHUB_SHA")}))
    for i, chunk in enumerate(chunks, 1):
        print(f"W20_RECEIPT_CHUNK {i}/{len(chunks)} {chunk}")
    print("W20_RECEIPT_END " + sha256(data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="op", required=True)
    prepare = commands.add_parser("prepare")
    prepare.add_argument("--packet", type=Path, required=True)
    check = commands.add_parser("run")
    for name in ("packet", "checker", "canonical", "formal", "results"):
        check.add_argument("--" + name, type=Path, required=True)
    receipt = commands.add_parser("archive")
    receipt.add_argument("--results", type=Path, required=True)
    receipt.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.op == "prepare":
        request = request_at(args.packet.resolve())
        values = {"checker_commit": request["checker_commit"], "submission_commit": request["submission_commit"], "formal_commit": FORMAL_COMMIT}
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
                for key, value in values.items():
                    stream.write(key + "=" + value + "\n")
        print(json.dumps(values, sort_keys=True))
        return 0
    if args.op == "archive":
        archive(args.results.resolve(), args.output.resolve())
        return 0
    return run(args)


if __name__ == "__main__":
    sys.exit(main())
