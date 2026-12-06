"""Validate the two complete private reduction modules and replay matched old/new checkpoints."""
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from diagnostics import diagnostic_blocks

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
    record("source.json", {"base": os.environ["BASE"], "formal": os.environ["FCPIN"],
                          "mathlib": os.environ["MATHPIN"], "worker": os.environ["GITHUB_SHA"],
                          "files": rows})


def command(label, arguments, timeout):
    record(label + ".command.json", arguments)
    start = time.monotonic()
    with (RESULTS / (label + ".stdout")).open("wb") as out, (RESULTS / (label + ".stderr")).open("wb") as err:
        result = subprocess.run(arguments, cwd=FORMAL, stdout=out, stderr=err, timeout=timeout)
    elapsed = round(time.monotonic() - start, 3)
    record(label + ".result.json", {"exit": result.returncode, "elapsed_seconds": elapsed})
    if result.returncode:
        for ext in (".stdout", ".stderr"):
            data = (RESULTS / (label + ext)).read_bytes()
            blocks = diagnostic_blocks(data.decode("utf-8", errors="replace"))
            record(label + ext + ".diagnostics.json", {
                "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(), "diagnostics": blocks})
            for block in blocks:
                print(block)
        for ext in (".stdout", ".stderr"):
            print((RESULTS / (label + ext)).read_text(encoding="utf-8", errors="replace")[-6500:])
    return result.returncode


def benchmark(endpoint, mode, problem):
    if endpoint == 3:
        x, width, blocks, start, delta = 11092009835083, 65536, 5, 9043968, -3516751370
    else:
        x, width, blocks, start, delta = 30110134441897, 131072, 8, 26214400, -10560245609
    name = f"SlicesBenchmark{endpoint}{mode}"
    namespace = f"W844MiddlePartitions{endpoint}"
    source = f"""import OMAReductions.{module(problem)}

namespace {name}
open {namespace} {namespace}.W844Large{endpoint}
"""
    if mode == "Original":
        source += f"""
noncomputable def originalBlock (A S : ℕ) : ℤ :=
  W844MiddleExact.fastSweepExact {x} {22301 if endpoint == 3 else 31110} A S PLm NLm MLm
    (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def originalRun (S n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun _ ih a => Int.add (originalBlock a S) (ih (Nat.add a S))) n A
"""
    oracle = "originalRun" if mode == "Original" else "runL"
    source += f"""
set_option maxRecDepth 200000 in
theorem checkpoint : {oracle} {width} {blocks} {start} = ({delta} : ℤ) := by decide +kernel

end {name}
#print axioms {name}.checkpoint
"""
    (FORMAL / (name + ".lean")).write_text(source, encoding="utf-8")
    (RESULTS / (name + ".lean")).write_text(source, encoding="utf-8")
    return command(name, ["lake", "env", "lean", "-j1", "-M", "5200", "-DwarningAsError=true",
                          name + ".lean"], 1500)


def check():
    RESULTS.mkdir(exist_ok=True)
    stage()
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
    original = json.loads((RESULTS / "original-diagnostics.json").read_text(encoding="utf-8"))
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
    # Only the generic prefix theorems changed since that archived failure.
    # The next complete replay is justified only if each failed source location
    # was inside that exact corrected fragment, which has just passed its own audit.
    if not positions or other or any(not 14 <= loc["line"] <= 108 for loc in positions):
        record("remaining-diagnostics.json", {"positions":positions,"unlocated":other})
        raise SystemExit("Remaining native source diagnostics need a correction before replay")
    built = []
    for endpoint in (3, 4):
        problem = PARENT + f".H{endpoint}.R1.H3.R1"
        code = command(f"build-{endpoint}", ["lake", "build", "OMAReductions." + module(problem)], 1500)
        if code == 0:
            built.append((endpoint, problem))
    if len(built) != 2:
        raise SystemExit(1)
    audit = "\n".join("import OMAReductions." + module(problem) for _, problem in built)
    theorem_names = []
    for endpoint, problem in built:
        ns = f"W844MiddlePartitions{endpoint}.W844MiddleExact"
        theorem_names += [ns + ".chunk_rank", ns + ".fastSweepSlices_eq", "OMA." + module(problem) + ".main"]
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
    failures = []
    for endpoint, problem in built:
        for mode in ("Sliced", "Original"):
            if benchmark(endpoint, mode, problem):
                failures.append((endpoint, mode))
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
