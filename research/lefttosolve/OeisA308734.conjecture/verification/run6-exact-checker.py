import base64, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path

env = os.environ
root = Path(env["GITHUB_WORKSPACE"])
out = root / "results"
work = Path(tempfile.mkdtemp(dir=env["RUNNER_TEMP"]))
env["LEAN_PATH"] = str(work) + os.pathsep + env.get("LEAN_PATH", "")
allow = {"propext", "Classical.choice", "Quot.sound"}
receipt = {
    "scope": "A308734 auxiliary Lean declarations; full conjecture remains open",
    "target": "OeisA308734.conjecture", "full_problem_proved": False,
    "repository": env["GITHUB_REPOSITORY"], "commit": env["GITHUB_SHA"],
    "run_id": env["GITHUB_RUN_ID"], "attempt": env["GITHUB_RUN_ATTEMPT"],
    "formal_commit": env["FORMAL_COMMIT"], "mathlib_commit": env["MATHLIB_COMMIT"],
    "lean_commit": env["LEAN_COMMIT"], "lean_archive_sha256": env["LEAN_ARCHIVE_SHA256"],
    "manifest_sha256": env["MANIFEST_SHA256"], "modules": [],
}

def lean(args, log):
    run = subprocess.run(["lean", "--root=" + str(work), *args],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(run.stdout)
    if run.returncode:
        print(run.stdout.decode(errors="replace"), flush=True)
        raise RuntimeError(f"{log.name}: Lean exited {run.returncode}")
    return run.stdout.decode()

def check_module(spec):
    name = spec["name"]
    filename = name + ".lean"
    path = Path(env["SOURCE_DIR"]) / filename
    src = (root / "evidence" / path).read_bytes()
    digest = hashlib.sha256(src).hexdigest()
    if digest != spec["sha256"]:
        raise RuntimeError(f"{path}: SHA-256 mismatch")
    (work / filename).write_bytes(src)
    (out / filename).write_bytes(src)
    lean(["-o", str(work / (name + ".olean")), str(work / filename)], out / (name + ".compile.log"))
    print(f"Compiled {filename} (exit 0, SHA-256 {digest})", flush=True)
    record = {"path": str(path), "sha256": digest, "bytes": len(src), "compile_exit": 0, "declarations": {}}
    for decl in spec["declarations"]:
        driver = f"import {name}\n/-! Exact auxiliary axiom audit. -/\n#print axioms {decl}\n"
        audit = work / "HelperAxiomAudit.lean"
        audit.write_text(driver)
        (out / (decl + ".audit.lean")).write_text(driver)
        raw = lean([str(audit)], out / (decl + ".axioms.log"))
        print(raw.rstrip(), flush=True)
        message = " ".join(raw.split())
        match = re.fullmatch(re.escape(f"'{decl}' depends on axioms: ") + r"\[([^\]]*)\]", message)
        if match:
            axioms = [s.strip() for s in match[1].split(",") if s.strip()]
        elif message == f"'{decl}' does not depend on any axioms":
            axioms = []
        else:
            raise RuntimeError(f"unrecognized output for {decl}: {message}")
        if set(axioms) - allow:
            raise RuntimeError(f"{decl} uses a disallowed axiom: {axioms}")
        record["declarations"][decl] = {"axioms": axioms, "audit_exit": 0}
    return record
failures = []
checked = set()
for spec in json.loads(env["MODULES_JSON"]):
    missing = set(spec.get("requires", [])) - checked
    if missing:
        failures.append({"module": spec["name"], "error": "prerequisite failed", "missing": sorted(missing)})
        print(f"Skipped {spec['name']}: prerequisite failed {sorted(missing)}", flush=True)
        continue
    try:
        receipt["modules"].append(check_module(spec))
        checked.add(spec["name"])
    except Exception as error:
        failures.append({"module": spec["name"], "error": str(error)})
        print(f"FAILED {spec['name']}: {error}", flush=True)
if failures:
    receipt.update(result="incomplete_failed_checks", failures=failures)
    (out / "partial-diagnostics.json").write_text(json.dumps(receipt, indent=2) + "\n")
    raise SystemExit("One or more exact-source checks failed; no success receipt issued")
receipt["result"] = "standalone_compile_and_axiom_checks_passed"
raw = (json.dumps(receipt, sort_keys=True, separators=(",", ":")) + "\n").encode()
(out / "receipt.json").write_bytes(raw)
print("HELPER_RECEIPT_SHA256:" + hashlib.sha256(raw).hexdigest())
print("HELPER_RECEIPT_BASE64:" + base64.b64encode(raw).decode())
