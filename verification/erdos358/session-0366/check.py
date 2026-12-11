#!/usr/bin/env python3
"""Strict source-bound replay of existing E358 research; never a stock verdict."""
import difflib
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path.cwd()
HARNESS, BASELINE, FORMAL, STAGE, RESULT = [ROOT / p for p in ["harness", "baseline", "formal", "stage", "result"]]
REL = Path("verification/erdos358/session-0366")
BASE = "effe35af06ac2e01ac83f4a57ce2153e4d4f18fa"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MODULES = ["PrimeBlockInjection", "PrimeBlockUpper", "MoserLengthSandwich", "MoserSublinearError"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = {
    "PrimeBlockInjection": ["total", "blocks", "weight_le_endpoint", "endpoint_mem", "sum_div_le_card"],
    "PrimeBlockUpper": ["odd_prime_gap", "odd_prime_span", "block_weight_lower", "card_le_odd_prime_counting_sum", "card_le_prime_counting_sum"],
    "MoserLengthSandwich": ["lengthClass", "lengthPrimes", "prefix_min", "length_upper", "length_lower", "moser_finite_sandwich"],
    "MoserSublinearError": ["eventually_large_prime_index", "prefix_superquadratic", "maxLength", "maxLength_cap", "maxLength_prefix", "primeLengthSum", "block_le_primeLengthSum", "length_error_sublinear"],
}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(name, data):
    (RESULT / name).write_text(json.dumps(data, indent=2) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def headers(text):
    # All original top-level theorem/definition headers use := as their body delimiter.
    pattern = r"(?m)^(?:(?:private|noncomputable)\s+)*(?:theorem|def)\s+([A-Za-z0-9_'.]+)\b([\s\S]*?):="
    result = {}
    for match in re.finditer(pattern, text):
        name = match.group(1)
        need(name not in result, "duplicate declaration header " + name)
        result[name] = " ".join(match.group(0).split())
    return result


def source():
    RESULT.mkdir(exist_ok=True)
    STAGE.mkdir(exist_ok=True)
    need(git(BASELINE, "rev-parse", "HEAD") == BASE, "baseline commit")
    manifest = json.loads((HARNESS / REL / "source-bindings.json").read_text())
    need(manifest["baseline_commit"] == BASE, "manifest baseline")
    need([row["module"] for row in manifest["sources"]] == MODULES, "module order")
    expected_names = ["Erdos358PrimeBlocks." + name for module in MODULES for name in NAMES[module]]
    need(manifest["audit_names"] == expected_names, "audit name inventory")
    copies = []
    for row in manifest["sources"]:
        name = row["module"]
        original = BASELINE / row["original_path"]
        candidate = HARNESS / row["candidate_path"]
        need(row["original_commit"] == BASE, "source baseline")
        need(sha(original) == row["original_sha256"], "original hash " + name)
        need(sha(candidate) == row["candidate_sha256"], "candidate hash " + name)
        need(original.stat().st_size == row["original_bytes"], "original size " + name)
        need(candidate.stat().st_size == row["candidate_bytes"], "candidate size " + name)
        need(git(BASELINE, "rev-parse", "HEAD:" + row["original_path"]) == row["original_blob"], "original Git blob")
        old, new = original.read_text(), candidate.read_text()
        original_headers, current_headers = headers(old), headers(new)
        expected_headers = dict(original_headers)
        header_layout_repairs = []
        if name == "MoserSublinearError":
            # The original uncompiled header tokenizes `<m` as Matroid notation.
            # Permit this one exact whitespace repair, preserving the intended Nat proposition.
            header = expected_headers["maxLength_prefix"]
            need(header.count("0<maxLength") == 1, "expected original lexical collision")
            expected_headers["maxLength_prefix"] = header.replace("0<maxLength", "0 < maxLength")
            header_layout_repairs.append({"declaration": "maxLength_prefix", "before": "0<maxLength", "after": "0 < maxLength"})
        need(expected_headers == current_headers, "changed declaration signatures " + name)
        need(not re.search(r"\b(?:sorry|admit|axiom)\b", new), "placeholder/custom axiom in " + name)
        need(not re.search(r"^\s*(?:unsafe|opaque)\b", new, re.M), "unsupported declaration in " + name)
        old_imports = [line for line in old.splitlines() if line.startswith("import ")]
        new_imports = [line for line in new.splitlines() if line.startswith("import ")]
        need(old_imports == new_imports, "changed imports " + name)
        shutil.copyfile(candidate, STAGE / (name + ".lean"))
        shutil.copyfile(candidate, RESULT / (name + ".lean"))
        patch = "".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                                            fromfile="baseline/" + name + ".lean", tofile="owned/" + name + ".lean"))
        (RESULT / (name + ".patch")).write_text(patch)
        audit = "import " + name + "\n\n" + "\n".join("#print axioms Erdos358PrimeBlocks." + n for n in NAMES[name]) + "\n"
        (STAGE / ("Audit_" + name + ".lean")).write_text(audit)
        (RESULT / ("Audit_" + name + ".lean")).write_text(audit)
        copies.append({**row, "original_headers": original_headers, "headers": current_headers,
                       "header_layout_repairs": header_layout_repairs,
                       "patch_sha256": sha(RESULT / (name + ".patch"))})
    shutil.copyfile(HARNESS / REL / "source-bindings.json", RESULT / "source-bindings.json")
    shutil.copyfile(HARNESS / REL / "check.py", RESULT / "check.py")
    write("source-authentication.json", {
        "session_id": "sess-20261211-2239-0366", "harness_commit": git(HARNESS, "rev-parse", "HEAD"),
        "baseline_commit": BASE, "sources": copies, "driver_sha256": sha(HARNESS / REL / "check.py"),
        "manifest_sha256": sha(HARNESS / REL / "source-bindings.json"),
        "audit_names": expected_names, "scope": "first-moment surrogate research only", "stock_verdict": None,
    })


def command(name, argv, seconds, env):
    records_file = RESULT / "commands.json"
    records = json.loads(records_file.read_text()) if records_file.exists() else []
    need(not any(row["name"] == name for row in records), "duplicate command name")
    out, err, resources = [RESULT / (name + "." + suffix) for suffix in ["stdout", "stderr", "resources"]]
    executed = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
    start = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        proc = subprocess.run(executed, cwd=STAGE, env=env, stdout=stdout, stderr=stderr)
    record = {"name": name, "argv": argv, "executed_argv": executed, "cwd": str(STAGE),
              "exit_code": proc.returncode, "seconds": time.monotonic() - start,
              "stdout_sha256": sha(out), "stderr_sha256": sha(err), "resources_sha256": sha(resources),
              "LEAN_PATH": env["LEAN_PATH"]}
    records.append(record)
    write("commands.json", records)
    print(json.dumps(record), flush=True)
    if proc.returncode:
        print(out.read_text(errors="replace")[-20000:], err.read_text(errors="replace")[-4000:], flush=True)
    need(proc.returncode == 0, name + " returned " + str(proc.returncode))
    return out, err


def diagnostics(out, err):
    need(err.read_bytes() == b"", "compiler stderr")
    messages = [json.loads(line) for line in out.read_text().splitlines() if line.strip()]
    need(not any(row.get("severity") in {"warning", "error"} for row in messages), "strict compiler diagnostic")
    return messages


def check():
    binding = json.loads((RESULT / "source-authentication.json").read_text())
    need(sha(HARNESS / REL / "check.py") == binding["driver_sha256"], "driver changed")
    need(git(FORMAL, "rev-parse", "HEAD") == FC, "Formal Conjectures pin")
    mathlib = FORMAL / ".lake/packages/mathlib"
    need(git(mathlib, "rev-parse", "HEAD") == MATHLIB, "Mathlib pin")
    subprocess.run(["git", "-C", str(FORMAL), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
    subprocess.run(["git", "-C", str(mathlib), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
    version = subprocess.check_output(["lean", "--version"], text=True)
    need(LEAN in version and "4.33.1" in version, "compiler version")
    raw_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    absolute_path = [str((FORMAL / part).resolve()) if not Path(part).is_absolute() else part
                     for part in raw_path.split(os.pathsep) if part]
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([*absolute_path, str(STAGE)])
    env["LEAN_NUM_THREADS"] = "1"
    pins = {"formal_conjectures": FC, "mathlib": MATHLIB, "lean_version": version.strip(),
            "lean_sha256": sha(Path(shutil.which("lean"))), "leanchecker_sha256": sha(Path(shutil.which("leanchecker"))),
            "lake_manifest_sha256": sha(FORMAL / "lake-manifest.json"),
            "packages": {p.name: git(p, "rev-parse", "HEAD") for p in sorted((FORMAL / ".lake/packages").iterdir()) if (p / ".git").exists()}}
    write("runtime-pins.json", pins)
    results = []
    write("module-results.json", {"status": "IN_PROGRESS", "modules": results})
    for row in binding["sources"]:
        name = row["module"]
        need(sha(STAGE / (name + ".lean")) == row["candidate_sha256"], "source changed")
        need(not (STAGE / (name + ".olean")).exists(), "preexisting candidate object")
        out, err = command(name + "-compile", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                              "-o", name + ".olean", name + ".lean"], 600, env)
        diagnostics(out, err)
        audit_name = "Audit_" + name
        out, err = command(name + "-axioms", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                              audit_name + ".lean"], 300, env)
        messages = diagnostics(out, err)
        audit_lines = (STAGE / (audit_name + ".lean")).read_text().splitlines()
        axioms = []
        for short in NAMES[name]:
            full = "Erdos358PrimeBlocks." + short
            line = audit_lines.index("#print axioms " + full) + 1
            reports = [m for m in messages if m.get("severity") == "information"
                       and m.get("data", "").startswith("'" + full + "' ")
                       and Path(m.get("fileName", "")).name == audit_name + ".lean"
                       and m.get("pos", {}).get("line") == line and m.get("pos", {}).get("column") == 0]
            need(len(reports) == 1, "named axiom report " + full)
            text = " ".join(reports[0]["data"].split())
            if text == "'" + full + "' does not depend on any axioms":
                used = []
            else:
                match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", text)
                need(match is not None, "unrecognized axiom report")
                used = [v.strip() for v in match[1].split(",") if v.strip()]
                need(set(used) <= ALLOWED, "forbidden axioms " + text)
            axioms.append({"name": full, "axioms": used, "report": text, "line": line})
        out, err = command(name + "-kernel", ["leanchecker", "-v", name], 600, env)
        need(err.read_bytes() == b"", "kernel stderr " + name)
        need("replaying " + name in out.read_text().splitlines(), "missing replay marker " + name)
        objects = []
        for path in sorted(STAGE.glob(name + ".olean*")):
            shutil.copyfile(path, RESULT / path.name)
            objects.append({"path": path.name, "bytes": path.stat().st_size, "sha256": sha(path)})
        need(any(p["path"] == name + ".olean" for p in objects), "missing object")
        results.append({"module": name, "status": "ACCEPTED_RESEARCH", "source_sha256": row["candidate_sha256"],
                        "objects": objects, "axioms": axioms, "warnings": 0,
                        "strict_warning_check": True, "synchronous_elaboration": True, "independent_kernel": True})
        write("module-results.json", {"status": "IN_PROGRESS", "modules": results})
    write("module-results.json", {"session_id": "sess-20261211-2239-0366", "status": "ACCEPTED_RESEARCH",
          "modules": results, "source_authentication_sha256": sha(RESULT / "source-authentication.json"),
          "runtime_pins_sha256": sha(RESULT / "runtime-pins.json"), "stock_verdict": None,
          "registered_H2_proved": False, "scope": "existing first-moment surrogate theorems only"})
    print((RESULT / "module-results.json").read_text(), flush=True)


def manifest():
    if RESULT.exists():
        entries = [{"path": str(p.relative_to(RESULT)), "bytes": p.stat().st_size, "sha256": sha(p)}
                   for p in sorted(RESULT.rglob("*")) if p.is_file() and p.name != "artifact-manifest.json"]
        write("artifact-manifest.json", {"files": entries})


if __name__ == "__main__":
    need(__debug__, "optimized Python is not supported")
    try:
        mode = sys.argv[1] if len(sys.argv) == 2 else ""
        need(mode in {"source", "check"}, "usage: check.py source|check")
        {"source": source, "check": check}[mode]()
    except Exception as error:
        if RESULT.exists():
            write("failure.json", {"mode": mode, "exception": type(error).__name__, "message": str(error)})
        raise
    finally:
        manifest()
