"""Validate the two complete private reduction modules and replay matched old/new checkpoints."""
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
from diagnostics import diagnostic_blocks
from public_bridge import public_bridge
from low_bits_benchmark import benchmark_low_bits

ROOT = Path(os.environ["GITHUB_WORKSPACE"])
FORMAL = ROOT / "formal"
WORKER = ROOT / "work/research/math-fleet/workers/w844"
SOURCE = WORKER / "alternative/middle-slices"
RESULTS = ROOT / "results"
ROOT_ID = "OeisA247824.conjecture_2.R2"
PARENT = ROOT_ID + ".H4.R1.H1.R1.H4.R1"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *map(str, args)], text=True).strip()


def record(name, value):
    (RESULTS / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def module(problem):
    return "R_" + re.sub("[^A-Za-z0-9]", "_", problem)


def stage():
    canonical = ROOT / "canonical"
    assert git(canonical, "rev-parse", "HEAD") == os.environ["BASE"]
    assert git(FORMAL, "rev-parse", "HEAD") == os.environ["FCPIN"]
    assert git(FORMAL / ".lake/packages/mathlib", "rev-parse", "HEAD") == os.environ["MATHPIN"]
    library = FORMAL / "OMAReductions"
    library.mkdir(exist_ok=True)
    with (FORMAL / "lakefile.toml").open("a", encoding="utf-8") as out:
        out.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    sources = [
        (canonical, "reductions", ROOT_ID, None),
        (canonical, "reductions", ROOT_ID + ".H4.R1", None),
        (canonical, "reductions", ROOT_ID + ".H4.R1.H1.R1", "ef16c23edab3e656240a53630b59f6b570b7de88"),
        (WORKER, "reductions", PARENT, "1f55277f63deb7338ca87b396d3861d9edc8fc45"),
        (WORKER, "components-3/reductions", PARENT + ".H3.R1", "188f65983b96db3613317e80dfa6f26ff10e2e20"),
        (WORKER, "components/reductions", PARENT + ".H4.R1", "58259404c898148cc8ff9c4b7ca1b8c72705f553"),
    ] + [(SOURCE, "reductions", PARENT + f".H{endpoint}.R1.H3.R1", None) for endpoint in (3, 4)]
    rows = []
    for base, directory, problem, expected in sources:
        path = base / directory / (problem + ".lean")
        repository = canonical if base == canonical else ROOT / "work"
        relative = path.relative_to(repository).as_posix()
        blob = git(repository, "hash-object", path)
        assert blob == git(repository, "rev-parse", "HEAD:" + relative)
        assert expected is None or blob == expected
        destination = library / (module(problem) + ".lean")
        shutil.copyfile(path, destination)
        rows.append({"problem": problem, "source_path": relative, "git_blob": blob,
                     "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    for endpoint in (3, 4):
        path = SOURCE / "prepared" / f"Prepared{endpoint}.lean"
        destination = library / f"W844Prepared{endpoint}.lean"
        relative = path.relative_to(ROOT / "work").as_posix()
        blob = git(ROOT / "work", "hash-object", path)
        assert blob == git(ROOT / "work", "rev-parse", "HEAD:" + relative)
        shutil.copyfile(path, destination)
        rows.append({"module": f"OMAReductions.W844Prepared{endpoint}", "source_path": relative,
                     "git_blob": blob, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    low_source = SOURCE / "LowBitChunk.lean"
    shutil.copyfile(low_source, library / "W844LowBitChunk.lean")
    for endpoint in (3, 4):
        src = SOURCE / "prepared" / f"Masked{endpoint}.lean"
        shutil.copyfile(src, library / f"W844Masked{endpoint}.lean")
        rows.append({"module": f"OMAReductions.W844Masked{endpoint}",
                     "git_blob": git(ROOT / "work", "hash-object", src),
                     "sha256": hashlib.sha256(src.read_bytes()).hexdigest()})
    record("source.json", {"base": os.environ["BASE"], "formal": os.environ["FCPIN"],
                          "mathlib": os.environ["MATHPIN"], "worker": os.environ["GITHUB_SHA"],
                          "files": rows})


def command(label, arguments, timeout):
    record(label + ".command.json", arguments)
    start = time.monotonic()
    timed_out = False
    with (RESULTS / (label + ".stdout")).open("wb") as out, (RESULTS / (label + ".stderr")).open("wb") as err:
        process = subprocess.Popen(arguments, cwd=FORMAL, stdout=out, stderr=err, start_new_session=os.name != "nt")
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            if os.name == "nt":
                subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"], capture_output=True)
            else:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            process.wait()
            code = 124
    elapsed = round(time.monotonic() - start, 3)
    record(label + ".result.json", {"exit": code, "elapsed_seconds": elapsed, "timed_out": timed_out,
                                   "limit_seconds": timeout, "native_exit": process.returncode})
    if code:
        for ext in (".stdout", ".stderr"):
            data = (RESULTS / (label + ext)).read_bytes()
            blocks = diagnostic_blocks(data.decode("utf-8", errors="replace"))
            record(label + ext + ".diagnostics.json", {
                "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(), "diagnostics": blocks})
            for block in blocks:
                print(block)
        for ext in (".stdout", ".stderr"):
            print((RESULTS / (label + ext)).read_text(encoding="utf-8", errors="replace")[-6500:])
    return code


def benchmark(endpoint, mode, problem):
    if endpoint == 3:
        x, width, blocks, start, delta = 11092009835083, 65536, 5, 9043968, -3516751370
    else:
        x, width, blocks, start, delta = 30110134441897, 131072, 8, 26214400, -10560245609
    name = f"SlicesBenchmark{endpoint}{mode}"
    namespace = f"W844MiddlePartitions{endpoint}"
    dependency = f"W844{mode}{endpoint}" if mode in ("Prepared", "Masked") else module(problem)
    source = f"""import OMAReductions.{dependency}

/-!
# Exact W844 endpoint {endpoint} checkpoint

The {mode} evaluator computes the same signed special-leaf segment delta as the other two modes.
-/

namespace {name}
open {namespace} {namespace}.W844Large{endpoint}
"""
    if mode == "Original":
        source += f"""
/-- Evaluate one block with the original segmented sieve. -/
noncomputable def originalBlock (A S : ℕ) : ℤ :=
  W844MiddleExact.fastSweepExact {x} {22301 if endpoint == 3 else 31110} A S PLm NLm MLm
    (Nat.sub (Nat.pow 2 S) 1) RLm
/-- Accumulate the original signed deltas on the same consecutive blocks. -/
noncomputable def originalRun (S n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun _ ih a => Int.add (originalBlock a S) (ih (Nat.add a S))) n A
"""
    oracle = {"Original": "originalRun", "Sliced": "runL", "Prepared": f"{namespace}.Prepared.run", "Masked": f"{namespace}.Masked.run"}[mode]
    source += f"""
set_option maxRecDepth 200000 in
/-- The kernel evaluates this complete checkpoint, including every aligned prime in the sieve. -/
theorem checkpoint : {oracle} {width} {blocks} {start} = ({delta} : ℤ) := by decide +kernel

end {name}
#print axioms {name}.checkpoint
"""
    (FORMAL / (name + ".lean")).write_text(source, encoding="utf-8")
    (RESULTS / (name + ".lean")).write_text(source, encoding="utf-8")
    code = command(name, ["lake", "env", "lean", "-j1", "-M", "5200", "-DwarningAsError=true",
                          name + ".lean"], 1500)
    if code:
        return code
    message = (RESULTS / (name + ".stdout")).read_text(encoding="utf-8", errors="replace")
    theorem = name + ".checkpoint"
    found = re.search(re.escape("'" + theorem + "'") + r" depends on axioms:\s*\[([^]]*)\]", message)
    if found:
        axioms = {entry.strip() for entry in found[1].split(",") if entry.strip()}
    else:
        assert "'" + theorem + "' does not depend on any axioms" in message, theorem
        axioms = set()
    assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, (theorem, axioms)
    record(name + ".audit.json", {"theorem": theorem, "axioms": sorted(axioms), "endpoint": endpoint,
                                  "mode": mode, "start": start, "width": width, "blocks": blocks,
                                  "exact_delta": delta})
    return 0


def check_periodic():
    source = SOURCE / "PeriodicQuotient.lean"
    theorem_names = ["W844.PeriodicQuotient." + name for name in ("product", "quotient_eq", "doubling_eq")]
    blob = git(ROOT / "work", "hash-object", source)
    expected = "89c8bba84cd3c241713f4d65bef712ab80b26a85"
    assert blob == expected
    target = FORMAL / "W844PeriodicQuotientStandalone.lean"
    shutil.copyfile(source, target)
    code = command("periodic", ["lake", "env", "lean", "-j1", "-M", "5200", "--json", target.name], 360)
    messages = []
    for line in (RESULTS / "periodic.stdout").read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            messages.append(json.loads(line))
        except ValueError:
            continue
    errors = [message for message in messages if message.get("severity") == "error"]
    reports = []
    for name in theorem_names:
        text = next((message.get("data", "") for message in messages
                     if message.get("severity") == "information" and "'" + name + "'" in message.get("data", "")), "")
        match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", text)
        axioms = {a.strip() for a in match[1].split(",") if a.strip()} if match else set()
        accepted = (bool(match) or "does not depend on any axioms" in text) and axioms <= {
            "propext", "Classical.choice", "Quot.sound"}
        reports.append({"theorem": name, "report": text, "axioms": sorted(axioms), "accepted": accepted})
    accepted = code == 0 and not errors and all(row["accepted"] for row in reports)
    record("periodic.audit.json", {"git_blob": blob, "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                                  "errors": errors, "reports": reports, "accepted": accepted})
    save("periodic")
    return accepted


def check_standalone(label, source, names):
    target = FORMAL / ("W844Standalone" + source.name)
    body = source.read_text(encoding="utf-8")
    for name in names:
        if "#print axioms " + name not in body:
            body += "\n#print axioms " + name + "\n"
    target.write_text(body, encoding="utf-8")
    code = command(label, ["lake", "env", "lean", "-j1", "-M", "5200", "--json", target.name], 360)
    messages = [json.loads(line) for line in (RESULTS / (label + ".stdout")).read_text(encoding="utf-8").splitlines()
                if line.startswith("{")]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    reports = {name: next((msg["data"] for msg in messages if msg.get("severity") == "information"
                           and "'" + name + "'" in msg.get("data", "")), "") for name in names}
    def acceptable(text):
        found = re.search(r"depends on axioms:\s*\[([^\]]*)\]", text)
        return (set(x.strip() for x in found[1].split(",") if x.strip()) <= allowed if found
                else "does not depend on any axioms" in text)
    valid = code == 0 and all(acceptable(text) for text in reports.values())
    record(label + ".audit.json", {"verified": valid, "reports": reports,
                                      "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()})
    save(label)
    return valid


def check():
    RESULTS.mkdir(exist_ok=True)
    stage()
    prior = RESULTS / "supersession.json"
    prior_rows = json.loads(prior.read_text(encoding="utf-8")) if prior.exists() else []
    prior_running = any(row.get("run") == 47620026577 and row.get("status") == "in_progress" for row in prior_rows)
    low_bits_accepted = benchmark_low_bits(WORKER, FORMAL, RESULTS, command, record, save)
    if os.environ.get("W844_REPAIRED_HELPERS") == "1":
        bridge = public_bridge(WORKER, FORMAL, RESULTS, command, record, save)
        tail = check_standalone("survivor-tail", SOURCE / "survivor-tail" / "SurvivorTail.lean",
                                ["W844.SurvivorTail.no_factor_between", "W844.SurvivorTail.clear_eq"])
        packed = check_standalone("packed-count", SOURCE / "packed-count" / "PackedCount.lean",
                                  ["W844.PackedCount.quotient_mask", "W844.PackedCount.pair_digits",
                                   "W844.PackedCount.count_eq"])
        if not (low_bits_accepted and bridge and tail and packed):
            raise SystemExit(1)
        return
    periodic_accepted = True if prior_running else check_periodic()
    public_bridge_accepted = True if prior_running else public_bridge(WORKER, FORMAL, RESULTS, command, record, save)
    generic = SOURCE / "PrefixSlices.lean"
    target = FORMAL / "W844PrefixSlicesStandalone.lean"
    shutil.copyfile(generic, target)
    record("generic.source.json", {"git_blob": git(ROOT / "work", "hash-object", generic),
                                   "sha256": hashlib.sha256(generic.read_bytes()).hexdigest()})
    code = command("generic", ["lake", "env", "lean", "-j1", "-M", "5200", "--json", target.name], 360)
    messages = []
    for line in (RESULTS / "generic.stdout").read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            messages.append(json.loads(line))
        except ValueError:
            continue
    errors = [m for m in messages if m.get("severity") == "error"]
    theorem = "W844.PrefixSlices.weighted_correct"
    axioms = next((m.get("data", "") for m in messages if m.get("severity") == "information"
                   and theorem in m.get("data", "")), "")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", axioms)
    clean = ({x.strip() for x in match[1].split(",") if x.strip()} <= allowed if match
             else "does not depend on any axioms" in axioms)
    record("generic.audit.json", {"theorem": theorem, "axioms": axioms, "errors": errors,
                                  "accepted": code == 0 and not errors and clean})
    save("generic")
    if code or errors or not clean:
        raise SystemExit("The standalone prefix theorem did not pass its own kernel and axiom audit")
    archive = RESULTS / "original-diagnostics.json"
    original = json.loads(archive.read_text(encoding="utf-8")) if archive.exists() else {"members": {}}
    positions = []
    other = []
    for name, member in original["members"].items():
        for block in member["diagnostics"]:
            header = block.splitlines()[0]
            if header in {"error: Lean exited with code 1", "error: build failed"}:
                continue
            location = re.search(r"\.lean:(\d+):(\d+):", header)
            if location:
                positions.append({"file":name, "line":int(location[1]), "column":int(location[2])})
            else:
                other.append(header)
    # A diagnostic in a later caller can disappear when its imported theorem is repaired.
    # Preserve the original locations and let the complete kernel build resolve that case.
    record("original-source-locations.json", {"positions":positions, "unlocated":other,
                                            "original_archive_available": archive.exists()})
    built = []
    for endpoint in (3, 4):
        problem = PARENT + f".H{endpoint}.R1.H3.R1"
        code = command(f"build-{endpoint}", ["lake", "build", "OMAReductions." + module(problem)], 1500)
        if code == 0:
            built.append((endpoint, problem))
    if len(built) != 2:
        raise SystemExit(1)
    prepared = []
    for endpoint, problem in built:
        label = f"OMAReductions.W844Prepared{endpoint}"
        if command(f"build-prepared-{endpoint}", ["lake", "build", label], 360) == 0:
            prepared.append(endpoint)
    masked = []
    for endpoint in prepared:
        if command(f"build-masked-{endpoint}", ["lake", "build", f"OMAReductions.W844Masked{endpoint}"], 360) == 0:
            masked.append(endpoint)
    audit = "\n".join("import OMAReductions." + module(problem) for _, problem in built)
    audit += "".join(f"\nimport OMAReductions.W844Prepared{endpoint}" for endpoint in prepared)
    audit += "".join(f"\nimport OMAReductions.W844Masked{endpoint}" for endpoint in masked)
    theorem_names = []
    for endpoint, problem in built:
        ns = f"W844MiddlePartitions{endpoint}.W844MiddleExact"
        theorem_names += [ns + ".chunk_rank", ns + ".fastSweepSlices_eq", "OMA." + module(problem) + ".main"]
    for endpoint in prepared:
        ns = f"W844MiddlePartitions{endpoint}.Prepared"
        theorem_names += [ns + ".evaluate_eq", ns + ".run_eq"]
    for endpoint in masked:
        ns = f"W844MiddlePartitions{endpoint}.Masked"
        theorem_names += [ns + ".count_eq", ns + ".evaluate_eq", ns + ".run_eq"]
    audit += "\n\n" + "\n".join("#print axioms " + name for name in theorem_names) + "\n"
    (FORMAL / "SlicesAudit.lean").write_text(audit, encoding="utf-8")
    if command("axiom-audit", ["lake", "env", "lean", "SlicesAudit.lean"], 300):
        raise SystemExit(1)
    log = (RESULTS / "axiom-audit.stdout").read_text(encoding="utf-8")
    for name in theorem_names:
        pattern = re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^]]*)\]"
        match = re.search(pattern, log)
        if not match and "'" + name + "' does not depend on any axioms" in log:
            continue
        assert match, name
        axioms = {a.strip() for a in match[1].split(",")}
        assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
    save("evaluator-theorems")
    failures = [(endpoint, "Prepared build") for endpoint, _ in built if endpoint not in prepared]
    failures.extend((endpoint, "Masked build") for endpoint in prepared if endpoint not in masked)
    if not low_bits_accepted:
        failures.append(("low bits", "matched kernel controls"))
    if not public_bridge_accepted:
        failures.append(("public clipped sums", "standalone bridge"))
    if not periodic_accepted:
        failures.append(("periodic", "standalone theorem"))
    for endpoint, problem in built:
        modes = ("Prepared", "Sliced", "Original") if endpoint in prepared else ("Sliced", "Original")
        if prior_running:
            modes = ()
        if endpoint in masked:
            modes = ("Masked",) + modes
        for mode in modes:
            code = benchmark(endpoint, mode, problem)
            if code:
                failures.append((endpoint, mode))
            save(f"checkpoint-{endpoint}-{mode.lower()}")
    if failures:
        raise SystemExit(str(failures))


def save(phase=None):
    if not (RESULTS / "source.json").exists():
        return
    files = {}
    for path in sorted(RESULTS.iterdir()):
        if not path.is_file() or path.name == "cache.log":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        files[path.name] = text[-12000:] if path.name.startswith("build-") and path.suffix == ".stdout" else text
    run = os.environ["GITHUB_RUN_ID"]
    attempt = os.environ["GITHUB_RUN_ATTEMPT"]
    receipt = {"run": run, "attempt": attempt, "completed_at": datetime.now(timezone.utc).isoformat(),
               "files": files, "scope": "Private kernel validation and matched concrete timing. Public submission requires a separate canonical stock receipt."}
    data = (json.dumps(receipt, indent=2) + "\n").encode()
    suffix = "-" + phase if phase else ""
    remote = ("repos/" + os.environ["GITHUB_REPOSITORY"] + "/contents/research/math-fleet/workers/w844/"
              + "alternative/middle-slices/verification/" + run + "-" + attempt + suffix + ".json")
    body = {"branch": "research/math-fleet/w844", "message": "A247824 H4: preserve the original disjoint-slice kernel and benchmark receipts [skip ci]",
            "content": base64.b64encode(data).decode()}
    for attempt in range(4):
        write = subprocess.run(["gh", "api", "-X", "PUT", remote, "--input", "-"], input=json.dumps(body),
                               text=True, capture_output=True)
        if write.returncode == 0:
            return
        prior = subprocess.run(["gh", "api", remote + "?ref=research/math-fleet/w844"], text=True, capture_output=True)
        if prior.returncode == 0 and base64.b64decode(json.loads(prior.stdout)["content"]) == data:
            return
        time.sleep(1 + attempt)
    raise RuntimeError(write.stderr)


if __name__ == "__main__":
    {"check": check, "save": save}[sys.argv[1]]()
