#!/usr/bin/env python3
"""Check exact research helper files; never an official target acceptance."""
import hashlib, json, os, re, secrets, subprocess, sys
from pathlib import Path

evidence, formal, receipt = map(lambda s: Path(s).resolve(), sys.argv[1:])
receipt.mkdir(parents=True, exist_ok=True)
packet = "research/math-fleet/workers/w17/runs/w17-20261204t0606z"
allowed = {"propext", "Classical.choice", "Quot.sound"}
outcome = {"target_verified": False, "helper_kernel_checked": False,
           "scope": "Only the research helpers listed in the immutable helper manifest",
           "evidence_commit": os.environ.get("GITHUB_SHA"), "files": []}

def run(argv, cwd, label, timeout=1200):
    stdout_path = receipt / (label + ".stdout.log")
    stderr_path = receipt / (label + ".stderr.log")
    with stdout_path.open("wb") as out, stderr_path.open("wb") as err:
        proc = subprocess.Popen(argv, cwd=cwd, stdout=out, stderr=err)
        timed_out = False
        try:
            rc = proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            proc.kill()
            proc.wait()
            rc = 124
    invocation = {"argv": argv, "cwd": str(cwd), "exit_code": rc, "timed_out": timed_out}
    (receipt / (label + ".invocation.json")).write_text(json.dumps(invocation, indent=2)+"\n")
    stdout, stderr = stdout_path.read_text(), stderr_path.read_text()
    if label.startswith("kernel-"):
        print("W17_KERNEL_COMMAND=" + json.dumps({**invocation, "stdout": stdout, "stderr": stderr}, sort_keys=True), flush=True)
    if rc:
        if not label.startswith("kernel-"):
            print(stdout); print(stderr)
        raise RuntimeError(label + " failed with " + str(rc))
    return stdout

try:
    if run(["git", "rev-parse", "HEAD"], evidence, "evidence-head").strip() != os.environ["GITHUB_SHA"]:
        raise ValueError("wrong evidence commit")
    if run(["git", "rev-parse", "HEAD"], formal, "formal-head").strip() != "9097e2f90e66d2f6244209cb1c07f7120d17ec53":
        raise ValueError("wrong formal pin")
    if (formal/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise ValueError("wrong Lean toolchain")
    manifest = (formal/"lake-manifest.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9":
        raise ValueError("wrong dependency manifest")
    helpers_raw = (evidence/packet/"verification/helper_manifest.json").read_bytes()
    helpers = json.loads(helpers_raw)
    (receipt/"helper_manifest.json").write_bytes(helpers_raw)
    run(["lake", "exe", "cache", "get"], formal, "cache", 1200)
    packages = json.loads(manifest)["packages"]
    outcome["packages"] = {}
    for p in packages:
        folder = formal/".lake/packages"/p["name"]
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=folder, text=True).strip()
        if actual != p["rev"]: raise ValueError("wrong package pin: "+p["name"])
        if subprocess.check_output(["git", "diff", "--name-only", "HEAD", "--"], cwd=folder, text=True).strip():
            raise ValueError("modified package "+p["name"])
        outcome["packages"][p["name"]] = actual
    version = run(["lean", "--version"], formal, "lean-version", 60).strip()
    if "4.33.1" not in version or "819816b2" not in version:
        raise ValueError("wrong compiler identity")
    outcome["lean_version"] = version
    for item in helpers:
        if not re.fullmatch(r"[A-Za-z0-9_]+\.lean", item["file"]):
            raise ValueError("invalid helper basename")
        names = item["declarations"]
        if not names or len(set(names)) != len(names) or not all(re.fullmatch(r"[A-Za-z0-9_.]+", n) for n in names):
            raise ValueError("invalid declaration list")
        source_path = evidence/packet/"helpers"/item["file"]
        source = source_path.read_bytes()
        text = source.decode()
        if not text.startswith("import Mathlib\n") or len(re.findall(r"(?m)^import ", text)) != 1:
            raise ValueError("unexpected helper imports")
        if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|sorryAx|implemented_by|extern|run_cmd|run_tac|elab|macro|initialize|builtin_initialize)\b|#(?:eval|print|reduce)|debug\.skipKernelTC", text):
            raise ValueError("forbidden helper source token")
        record = {"file": item["file"], "source_sha256": hashlib.sha256(source).hexdigest(),
                  "source_bytes": len(source), "helper_kernel_checked": False}
        outcome["files"].append(record)
        (receipt/item["file"]).write_bytes(source)
        nonce = "W17_AUDIT_" + secrets.token_hex(16)
        guard = "\n#eval IO.println " + json.dumps(nonce) + "\n" + "\n".join("#print axioms "+n for n in names) + "\n"
        staged = formal/("MathFleetCheck"+item["file"])
        staged.write_bytes(source + guard.encode())
        (receipt/(item["file"]+".staged")).write_bytes(staged.read_bytes())
        try:
            log = run(["lake", "env", "lean", str(staged)], formal, "kernel-"+item["file"], 1800)
            markers = list(re.finditer(r"(?m)^"+re.escape(nonce)+r"\r?$", log))
            if len(markers) != 1: raise ValueError("missing or ambiguous final audit nonce")
            audit_text = log[markers[0].end():]
            audit = {}
            for name in names:
                reports = re.findall(re.escape("'"+name+"'")+r" (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])", audit_text)
                if len(reports) != 1: raise ValueError("missing or ambiguous axiom report: "+name)
                m = re.search(r"depends on axioms: \[([^\]]*)\]", reports[0])
                axioms = [x.strip() for x in m.group(1).split(",") if x.strip()] if m else []
                if not set(axioms) <= allowed: raise ValueError("forbidden axiom in "+name)
                audit[name] = axioms
            if source_path.read_bytes() != source: raise ValueError("source mutated")
            record.update(axioms=audit, helper_kernel_checked=True, kernel_exit_code=0)
        except Exception as ex:
            record["error"] = str(ex)
    outcome["helper_kernel_checked"] = bool(outcome["files"]) and all(f["helper_kernel_checked"] for f in outcome["files"])
except Exception as ex:
    outcome["error"] = str(ex)
finally:
    (receipt/"result.json").write_text(json.dumps(outcome, indent=2, sort_keys=True)+"\n")
    sums = [hashlib.sha256(p.read_bytes()).hexdigest()+"  "+p.name
            for p in sorted(receipt.iterdir()) if p.is_file() and p.name != "SHA256SUMS"]
    (receipt/"SHA256SUMS").write_text("\n".join(sums)+"\n")
    print("W17_HELPER_RECEIPT="+json.dumps(outcome, sort_keys=True), flush=True)
sys.exit(0 if outcome["helper_kernel_checked"] else 1)
