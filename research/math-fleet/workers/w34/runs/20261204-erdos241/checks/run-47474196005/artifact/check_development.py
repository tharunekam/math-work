#!/usr/bin/env python3
"""Compile research modules; this is not the official OMA checker."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from threading import Lock

LOG_LOCK = Lock()
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
PREFIX = Path("research/math-fleet/workers/w34/runs")
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


LOWER_BRIDGE = "W34VerifiedLowerBridge"
LOWER_MODULE = "W34CanonicalLower"
LOWER_REV = "376d9f4680c31697433c5452c268a9c3feadc85c"
LOWER_PATH = "proofs/Erdos241.erdos_241.variants.lower_bound.lean"
LOWER_BLOB = "38dbff67cd4b942e4701b62ae5c4d418c9a4eeed"
LOWER_SHA256 = "fbec7c51522446809f272bad714e65466ba1d1b089cc294a6b115bee62a2e33a"
LOWER_BYTES = 152967
LOWER_URL = ("https://raw.githubusercontent.com/lefttosolve2/open-math-agents/"
             + LOWER_REV + "/" + LOWER_PATH)

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()

def snapshot(formal):
    require(git(formal, "rev-parse", "HEAD") == FORMAL, "wrong Formal Conjectures commit")
    raw = (formal / "lake-manifest.json").read_bytes()
    require(sha(raw) == MANIFEST, "wrong package manifest")
    require((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "wrong Lean toolchain")
    require(not git(formal, "diff", "--name-only", "HEAD", "--"), "modified runtime source")
    pins = {}
    for p in json.loads(raw)["packages"]:
        name, rev = p["name"], p["rev"]
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name), "invalid package name")
        root = formal / ".lake/packages" / name
        require(git(root, "rev-parse", "HEAD") == rev, "wrong package commit: " + name)
        require(not git(root, "diff", "--name-only", "HEAD", "--"), "modified package: " + name)
        pins[name] = rev
    return {"formal_commit": FORMAL, "manifest_sha256": MANIFEST, "packages": pins}

def invoke(command, cwd, env, folder, label, timeout):
    start = time.monotonic()
    with (folder / (label + ".log")).open("wb") as log:
        proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=log,
                                stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            code = 124
    result = {"argv": command, "cwd": str(cwd), "exit_code": code,
              "elapsed_seconds": round(time.monotonic() - start, 3)}
    save(folder / (label + ".invocation.json"), result)
    raw = (folder / (label + ".log")).read_text(errors="replace")
    if raw.strip():
        with LOG_LOCK:
            print(label + ":\n" + raw, flush=True)
    require(code == 0, label + " exited " + str(code))
    return raw

def audit(raw, declarations):
    chunks = re.split(r"(?m)(?=^'[^'\n]+' (?:depends on axioms:|does not depend on any axioms))", raw)
    require(not chunks[0].strip() and len(chunks) == len(declarations) + 1,
            "unexpected or incomplete axiom output")
    result = {}
    for decl, chunk in zip(declarations, chunks[1:], strict=True):
        report = " ".join(chunk.split())
        prefix = re.escape("'" + decl + "'")
        match = re.fullmatch(prefix + r" depends on axioms: \[([^\]]*)\]", report)
        if match:
            used = {s.strip() for s in match[1].split(",") if s.strip()}
        else:
            require(report == "'" + decl + "' does not depend on any axioms",
                    "unrecognized axiom report for " + decl)
            used = set()
        require(used <= ALLOW, "disallowed axioms for " + decl + ": " + str(sorted(used - ALLOW)))
        result[decl] = sorted(used)
    return result


def fetch_canonical_lower():
    """Read the byte-identical source mirror shipped with this worker."""
    source = Path(__file__).resolve().parent / "dependencies" / (LOWER_MODULE + ".lean")
    require(source.is_file() and not source.is_symlink(), "pinned canonical lower mirror is missing")
    with source.open("rb") as mirror:
        return mirror.read(LOWER_BYTES + 1)


def build_canonical_lower(work, formal, env, out, receipt, names):
    folder = out / "prerequisite-canonical-lower"
    folder.mkdir()
    entry = {"module": LOWER_MODULE, "theorem": "OMA.solution",
             "repository": "lefttosolve2/open-math-agents", "commit": LOWER_REV,
             "path": LOWER_PATH, "url": LOWER_URL, "git_blob": LOWER_BLOB,
             "worker_mirror": "research/math-fleet/workers/w34/checker/dependencies/W34CanonicalLower.lean",
             "sha256": LOWER_SHA256, "bytes": LOWER_BYTES, "status": "failed"}
    receipt.setdefault("prerequisites", []).append(entry)
    save(out / "development-receipt.json", receipt)
    source = work / (LOWER_MODULE + ".lean")
    compiled = source.with_suffix(".olean")
    check = work / "W34CanonicalLowerAudit.lean"
    owns_outputs = False
    try:
        require(LOWER_MODULE not in names and "W34CanonicalLowerAudit" not in names,
                "reserved canonical dependency module name")
        require(not source.exists() and not compiled.exists() and not check.exists(),
                "canonical dependency work path already occupied")
        data = fetch_canonical_lower()
        require(len(data) == LOWER_BYTES and sha(data) == LOWER_SHA256,
                "canonical lower proof length or SHA-256 mismatch")
        header = ("blob " + str(len(data)) + "\0").encode()
        require(hashlib.sha1(header + data).hexdigest() == LOWER_BLOB,
                "canonical lower proof Git blob mismatch")
        source.write_bytes(data)
        owns_outputs = True
        invoke(["lean", "--root=" + str(work), "-o", str(compiled), str(source)],
               formal, env, folder, "compile", 1800)
        entry["compile_exit"] = 0
        require(compiled.is_file(), "missing canonical lower proof object")
        check.write_text("import " + LOWER_MODULE + "\n\n"
                         "/-! Audit of the canonical Erdős 241 lower-bound proof. -/\n\n"
                         "#print axioms OMA.solution\n")
        shutil.copyfile(check, folder / "AxiomAudit.lean")
        raw = invoke(["lean", "--root=" + str(work), str(check)],
                     formal, env, folder, "axioms", 900)
        entry["axioms"] = audit(raw, ["OMA.solution"])
        entry["audit_exit"] = 0
        entry["olean_sha256"] = sha(compiled.read_bytes())
        entry["status"] = "built"
    except Exception as error:
        entry["error"] = str(error)
        if owns_outputs:
            compiled.unlink(missing_ok=True)
    save(folder / "reference.json", entry)
    save(out / "development-receipt.json", receipt)
    return entry

def audit_module(index, spec, row, folder, work, formal, env, timeout):
    if row.get("compile_exit") != 0:
        return row
    try:
        check = work / ("W34Audit" + str(index) + ".lean")
        require(not check.exists(), "audit filename collides with source")
        check.write_text("import " + spec["module"] + "\n\n" +
                         "/-! Standard-axiom audit of the requested development declarations. -/\n\n" +
                         "".join("#print axioms " + d + "\n" for d in spec["declarations"]))
        shutil.copyfile(check, folder / "AxiomAudit.lean")
        raw = invoke(["lean", "--root=" + str(work), str(check)],
                     formal, env, folder, "axioms", timeout)
        row["axioms"] = audit(raw, spec["declarations"])
        row["status"] = "compiled_and_audited"
    except Exception as error:
        row["error"] = str(error)
    return row

def check_modules(copied, work, formal, env, out, timeout, receipt, blocked=None):
    def record(future):
        receipt["modules"].append(future.result())
        save(out / "development-receipt.json", receipt)

    # Each compiler reads previously built modules in manifest order. The preceding
    # axiom check reads its finished .olean and writes only its own artifact folder.
    with ThreadPoolExecutor(max_workers=1) as audits:
        previous = None
        for i, (spec, local) in enumerate(copied):
            row = {"module": spec["module"], "source": spec["source"],
                   "sha256": spec["sha256"], "status": "failed"}
            folder = out / ("module-" + str(i))
            folder.mkdir()
            try:
                if blocked and spec["module"] in blocked:
                    raise ValueError(blocked[spec["module"]])
                invoke(["lean", "--root=" + str(work), "-o", str(local.with_suffix(".olean")), str(local)],
                       formal, env, folder, "compile", timeout)
                row["compile_exit"] = 0
            except Exception as error:
                row["error"] = str(error)
            if previous is not None:
                record(previous)
            previous = audits.submit(audit_module, i, spec, row, folder, work, formal, env, timeout)
        if previous is not None:
            record(previous)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "formal", "results"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--request", required=True)
    a = p.parse_args()
    evidence, formal, out = a.evidence.resolve(), a.formal.resolve(), a.results.resolve()
    out.mkdir(parents=True, exist_ok=True)
    receipt = {"schema_version": 1, "scope": "development_modules",
               "official_checked": False, "status": "running", "modules": [],
               "run_id": os.environ.get("GITHUB_RUN_ID"),
               "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    save(out / "development-receipt.json", receipt)
    try:
        request_path = (evidence / a.request).resolve()
        require(request_path.is_relative_to(evidence), "request escapes evidence")
        request = json.loads(request_path.read_text())
        require(request.get("schema_version") == 1, "unsupported request")
        specs = request["modules"]
        require(isinstance(specs, list) and specs, "no requested modules")
        timeout = request.get("timeout_seconds", 900)
        require(type(timeout) is int and 1 <= timeout <= 1800, "invalid module timeout")
        receipt["evidence_commit"] = git(evidence, "rev-parse", "HEAD")
        require(receipt["evidence_commit"] == os.environ["GITHUB_SHA"], "wrong evidence commit")
        shutil.copyfile(request_path, out / "request.json")
        receipt["request_sha256"] = sha(request_path.read_bytes())
        receipt["driver_sha256"] = sha(Path(__file__).read_bytes())
        shutil.copyfile(__file__, out / "check_development.py")
        before = snapshot(formal)
        receipt["runtime"] = before
        version = subprocess.check_output(["lean", "--version"], cwd=formal, text=True)
        require("version 4.33.1," in version and LEAN in version, "wrong Lean compiler")
        receipt["lean_version"] = version.strip()
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and k not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        needs_lower = any(spec.get("module") == LOWER_BRIDGE for spec in specs)
        if needs_lower or any(spec.get("module") == "W34UpstreamBridge" for spec in specs):
            prerequisite = out / "prerequisite-erdos241"
            prerequisite.mkdir()
            source_rel = Path("FormalConjectures/ErdosProblems/241.lean")
            upstream_source = (formal / source_rel).read_bytes()
            (prerequisite / "241.lean").write_bytes(upstream_source)
            entry = {"module": "FormalConjectures.ErdosProblems.«241»",
                     "purpose": "definition-only bridge; upstream conjecture proofs are not used",
                     "source": source_rel.as_posix(), "source_sha256": sha(upstream_source),
                     "formal_commit": FORMAL, "status": "failed"}
            receipt["prerequisites"] = [entry]
            save(out / "development-receipt.json", receipt)
            invoke(["lake", "--wfail", "build", "FormalConjectures.ErdosProblems.«241»"],
                   formal, env, prerequisite, "build", 1800)
            olean = formal / ".lake/build/lib/lean/FormalConjectures/ErdosProblems/241.olean"
            require(olean.is_file(), "missing compiled upstream definition module")
            entry["olean_sha256"] = sha(olean.read_bytes())
            entry["status"] = "built"
            require(snapshot(formal) == before, "runtime changed during prerequisite build")
            save(out / "development-receipt.json", receipt)
        with tempfile.TemporaryDirectory(prefix="w34-lean-", dir=os.environ["RUNNER_TEMP"]) as tmp:
            work = Path(tmp)
            env["LEAN_PATH"] = str(work) + os.pathsep + env.get("LEAN_PATH", "")
            names, copied = set(), []
            for spec in specs:
                name, rel = spec["module"], Path(spec["source"])
                require(NAME.fullmatch(name) is not None and name not in names, "invalid/duplicate module")
                names.add(name)
                require(not rel.is_absolute() and ".." not in rel.parts and rel.suffix == ".lean"
                        and rel.is_relative_to(PREFIX), "invalid source path")
                source = evidence / rel
                require(source.is_file() and not source.is_symlink()
                        and source.resolve().is_relative_to(evidence), "invalid source")
                raw = source.read_bytes()
                require(re.fullmatch(r"[0-9a-f]{64}", spec["sha256"]) and sha(raw) == spec["sha256"],
                        "source hash mismatch: " + str(rel))
                decls = spec["declarations"]
                require(isinstance(decls, list) and decls and len(set(decls)) == len(decls)
                        and all(isinstance(d, str) and NAME.fullmatch(d) for d in decls),
                        "invalid declarations")
                local = work / (name.replace(".", "/") + ".lean")
                local.parent.mkdir(parents=True, exist_ok=True)
                local.write_bytes(raw)
                archive = out / "sources" / rel
                archive.parent.mkdir(parents=True, exist_ok=True)
                archive.write_bytes(raw)
                copied.append((spec, local))
            blocked = {}
            if needs_lower:
                entry = build_canonical_lower(work, formal, env, out, receipt, names)
                if entry["status"] != "built":
                    blocked[LOWER_BRIDGE] = "canonical lower prerequisite failed: " + entry["error"]
            check_modules(copied, work, formal, env, out, timeout, receipt, blocked)
            require(snapshot(formal) == before, "runtime changed during compilation")
            require(all(r["status"] == "compiled_and_audited" for r in receipt["modules"]),
                    "one or more research modules failed")
        receipt["status"] = "development_passed"
    except Exception as error:
        receipt["status"] = "development_failed"
        receipt["error"] = str(error)
    finally:
        save(out / "development-receipt.json", receipt)
        sums = [sha(f.read_bytes()) + "  " + f.relative_to(out).as_posix()
                for f in sorted(out.rglob("*")) if f.is_file() and f.name != "SHA256SUMS"]
        (out / "SHA256SUMS").write_text("\n".join(sums) + "\n")
        print(json.dumps(receipt, sort_keys=True), flush=True)
    return 0 if receipt["status"] == "development_passed" else 1

if __name__ == "__main__":
    sys.exit(main())
