import hashlib, json, os, pathlib, re, signal, subprocess, time

base = pathlib.Path.cwd()
results, formal = base / "results", base / "formal"
pins = {"FivePowerTorsion":"e4bc8767a27baea3ecdca95e8d93f084a12f444d","FiveOddTorsionTransport":"167dc8ec2e77e4a604367e2407d09b4b5c3e316e","FiveRegisteredPrimeTorsion":"1dc755b8ef4068a8cffea8f8a9f65d5b9963eecd"}
order = ["FivePowerTorsion","FiveOddTorsionTransport","FiveRegisteredPrimeTorsion"]
expected_audits = {"FivePowerTorsion":3,"FiveOddTorsionTransport":5,"FiveRegisteredPrimeTorsion":2}
source_commit = "72a4bf26bb69d9de7bd393516acd18f8562d52d8"
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}

def lean_code(data):
    text = data.decode("utf-8")
    result = []
    i, depth = 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            result.append(" ")
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            result.append(" ")
        elif text[i] == '"':
            result.append(" ")
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    result.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            result.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(result)

def audit_output(log, expected):
    reports = re.findall(
        r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms|required no axioms)",
        log, re.DOTALL)
    used = {entry.strip() for group in reports for entry in group.split(",") if entry.strip()}
    return {"expected": expected, "reports": len(reports), "used": sorted(used),
            "ok": expected > 0 and len(reports) == expected and used <= allowed_axioms}

actual_source = subprocess.check_output(
    ["git", "-C", str(base / "proof"), "rev-parse", "HEAD"], text=True).strip()
assert actual_source == source_commit, (actual_source, source_commit)
assert len(order) == len(set(order)) == len(pins)
assert set(order) == set(pins) == set(expected_audits)
sources, dependencies = {}, {}
for module in order:
    source = base / "proof" / os.environ["SOURCE_DIR"] / (module + ".lean")
    data = source.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert blob == pins[module], (module, blob, pins[module])
    code = lean_code(data)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", code), module
    assert len(re.findall(r"(?m)^#print axioms ", code)) == expected_audits[module], module
    imports = [name for line in re.findall(r"(?m)^\s*import\s+([^\n]+)", code)
               for name in line.split()]
    local = [name for name in imports if not name.startswith(("Mathlib", "Lean", "Init", "Std", "Batteries"))]
    assert all(name in pins for name in local), (module, local)
    dependencies[module] = local
    sources[module] = data
    (formal / (module + ".lean")).write_bytes(data)
    (results / (module + ".lean")).write_bytes(data)

seen = set()
for module in order:
    assert set(dependencies[module]) <= seen, (module, dependencies[module])
    seen.add(module)
manifest = {"source_commit": source_commit, "module_count": len(order),
            "audit_count": sum(expected_audits.values()), "order": order,
            "git_blobs": pins, "dependencies": dependencies}
(results / "source-manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
print("Staged", len(order), "immutable modules with", sum(expected_audits.values()),
      "audit roots and complete local dependencies", flush=True)

def run_bounded(command):
    remaining = float(os.environ["PILOT_DEADLINE"]) - time.time() - 30
    if remaining <= 0:
        result = subprocess.CompletedProcess(command, None, b"PILOT_BUDGET_EXHAUSTED\n")
        result.harness_exit = 124
        result.terminated_returncode = None
        return result
    process = subprocess.Popen(command, cwd=formal, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        output, _ = process.communicate(timeout=min(90, remaining))
        result = subprocess.CompletedProcess(command, process.returncode, output)
        result.harness_exit = None
        result.terminated_returncode = None
        return result
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        output, _ = process.communicate()
        result = subprocess.CompletedProcess(command, None, output + b"\nPILOT_COMPILER_TIMEOUT\n")
        result.harness_exit = 124
        result.terminated_returncode = process.returncode
        return result

receipts, strict_closure, diagnostic_usable = [], {}, {}
for module in order:
    data = sources[module]
    output = pathlib.Path(".lake/build/lib/lean") / (module + ".olean")
    target = formal / output
    target.parent.mkdir(parents=True, exist_ok=True)
    target.unlink(missing_ok=True)
    command = ["lake", "env", "lean", "-j1", "-M3500", "-DElab.async=false", "-DwarningAsError=true",
               "-o", str(output), module + ".lean"]
    started = time.monotonic()
    run = run_bounded(command)
    log = run.stdout.decode("utf-8", errors="replace")
    (results / (module + ".log")).write_bytes(run.stdout)
    audit = audit_output(log, expected_audits[module])
    strict_ok = run.returncode == 0 and audit["ok"]
    closure_ok = strict_ok and all(strict_closure[d] for d in dependencies[module])
    receipt = {"module": module, "git_blob": pins[module],
               "sha256": hashlib.sha256(data).hexdigest(), "source_commit": source_commit,
               "command": command, "exit": run.returncode, "native_exit": run.returncode,
               "harness_exit": run.harness_exit, "terminated_returncode": run.terminated_returncode,
               "seconds": round(time.monotonic() - started, 3), "stdout": log,
               "axiom_audit": audit, "strict_source_accepted": strict_ok,
               "strict_dependency_closure": closure_ok,
               "local_dependencies": dependencies[module]}
    strict_closure[module] = closure_ok
    diagnostic_usable[module] = strict_ok
    if not strict_ok:
        target.unlink(missing_ok=True)
        # A diagnostic pass may expose downstream errors after warning-only failures.
        # Its output never makes this source or its strict dependency closure accepted.
        if audit["ok"]:
            diagnose = [arg for arg in command if arg != "-DwarningAsError=true"]
            trial = run_bounded(diagnose)
            diagnostic_log = trial.stdout.decode("utf-8", errors="replace")
            diagnostic_audit = audit_output(diagnostic_log, expected_audits[module])
            usable = trial.returncode == 0 and diagnostic_audit["ok"]
            diagnostic_usable[module] = usable
            receipt["diagnostic"] = {"command": diagnose, "exit": trial.returncode,
                                 "harness_exit": trial.harness_exit,
                                 "terminated_returncode": trial.terminated_returncode,
                                     "strict": False, "usable_for_dependency_diagnosis": usable,
                                     "axiom_audit": diagnostic_audit, "stdout": diagnostic_log}
            (results / (module + ".diagnostic.log")).write_bytes(trial.stdout)
            if not usable:
                target.unlink(missing_ok=True)
    receipts.append(receipt)
    (results / "receipts.json").write_text(json.dumps(receipts, indent=2), encoding="utf-8")
    print(module, "exit", run.returncode, "strict", strict_ok,
          "strict dependency closure", closure_ok, "\n" + log, flush=True)

summary = {"source_commit": source_commit, "modules": len(receipts),
           "strict_passed": sum(r["strict_source_accepted"] for r in receipts),
           "complete_strict_dependency_closures": sum(r["strict_dependency_closure"] for r in receipts),
           "audit_roots": sum(expected_audits.values()),
           "accepted": all(r["strict_dependency_closure"] for r in receipts)}
(results / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
print(json.dumps(summary, indent=2), flush=True)
if not summary["accepted"]:
    raise SystemExit(1)
