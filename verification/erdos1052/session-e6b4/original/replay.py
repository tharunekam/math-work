"""Recheck the repaired cofactor sources against the original pinned catalogue and Mathlib."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path


ROOT = Path.cwd().resolve()
EVIDENCE = ROOT / "evidence"
FORMAL = ROOT / "formal"
CHECKER = ROOT / "checker"
RESULTS = ROOT / "results"
SESSION_DIR = "verification/erdos1052/coprime-cofactors/session-6070"
ORIGINAL_DIR = "research/math-fleet/workers/w154/valuation53"
CANONICAL_MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FOUNDATIONAL = {"propext", "Classical.choice", "Quot.sound"}
QR = ("CofactorReciprocityQR", f"{SESSION_DIR}/CofactorReciprocityQR.lean",
      "4ccb1193110dd39db4e5e4e5678d2c70659a777e21e804b325202d74b32d2f13")
ORIGINALS = [
    ("Repeated53Levels", f"{ORIGINAL_DIR}/Repeated53Levels.lean",
     "48051836f75e85b0688e983db26d51cee3e24d705ee440a70062e482b93d48b5"),
    ("UnitaryOrdinaryPaths", f"{ORIGINAL_DIR}/UnitaryOrdinaryPaths.lean",
     "240e13a05ca3823f1951a4aba758e0fa7d8601b39d53655bc3123c904fb47b30"),
    ("Unitary53OddPaths", f"{ORIGINAL_DIR}/Unitary53OddPaths.lean",
     "074e27bbb48e0c41e716af6574b634b4c22d840b7d356b06bfd596049b28dbae"),
    ("CoprimeCofactorObstructions", "lemmas/CoprimeCofactorObstructions.lean",
     "eaf08357468f8dba90150e1961e46b5555eeb84884705a46753e6111baab44ec"),
    ("BinaryCofactorObstructions", "lemmas/BinaryCofactorObstructions.lean",
     "70c54c26182d3cb5eebb3eef1c9f21db36f8145d0aec5f6698b9264a3f062836"),
]
NAMES = {
    "CofactorReciprocityQR": ["Level18Uniform.reciprocity_seed"],
    "CoprimeCofactorObstructions": [
        "Uniform53.exists_seed_progression", "Level18Uniform.reciprocity_seed",
        "Uniform53.excludes_class", "Uniform53.exists_coprime_obstruction",
        "Uniform53.arbitrary_progression_gaps",
    ],
    "BinaryCofactorObstructions": [
        "BinaryCofactor53.forbidden_binary_divisor", "BinaryCofactor53.fresh_binary_divisor",
        "BinaryCofactor53.explicit_binary_divisors", "BinaryCofactor53.arbitrary_binary_gaps",
    ],
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_axioms(output, names):
    """Parse every line, including wrapped lists, and require one result per declaration."""
    pattern = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*")
    rest = output.strip()
    found = {}
    while rest:
        match = pattern.match(rest)
        if not match:
            raise ValueError(f"Unexpected axiom audit output: {rest[:500]}")
        name, listed = match.groups()
        axioms = [a.strip() for a in listed.split(",")] if listed else []
        if name in found or name not in names or not set(axioms) <= FOUNDATIONAL:
            raise ValueError(f"Unexpected axiom result: {name} {axioms}")
        found[name] = axioms
        rest = rest[match.end():]
    if set(found) != set(names):
        raise ValueError(f"Missing axiom results: {set(names) - set(found)}")
    return found


def stage_source(module, source):
    """Demote exactly the duplicate section docstring; preserve the immutable input."""
    original = source.read_bytes()
    if module != "CoprimeCofactorObstructions":
        return original, None
    if hashlib.sha256(original).hexdigest() != "eaf08357468f8dba90150e1961e46b5555eeb84884705a46753e6111baab44ec":
        raise ValueError("Coprime source changed before duplicate-docstring repair")
    before = (b"/-!\nFor every dyadic valuation of the repeated-53 exponent, rule out odd\n"
              b"multiples of arbitrarily large divisors coprime to any given positive integer.\n-/")
    if original.count(before) != 1 or original.count(b"/-!") != 2:
        raise ValueError("Expected exactly one duplicate section docstring")
    derived = original.replace(before, before.replace(b"/-!", b"/-", 1), 1)
    expected = "ac3e6b59b06365724ef62b96d23e158e3b7e348e8228ae37f454890cf32fd4ee"
    actual = hashlib.sha256(derived).hexdigest()
    if actual != expected:
        raise ValueError("Unexpected derived cofactor source bytes")
    return derived, {"kind": "duplicate-module-docstring-to-section-comment",
                     "source_sha256": hashlib.sha256(original).hexdigest(),
                     "derived_sha256": actual,
                     "change": "Delete only the ! in the second /-! opening; all declarations and proof tokens unchanged."}


def replay(mode):
    if mode not in {"qr", "originals"}:
        raise ValueError("Choose qr or originals")
    stage = ROOT / ("stage-" + mode)
    stage.mkdir()
    RESULTS.mkdir(exist_ok=True)
    output = RESULTS / mode
    output.mkdir()
    record = {"status": "running", "commits": {}, "sources": {}, "commands": [],
              "objects": {}, "axioms": {}, "staged_sources": {}, "derived_repairs": {},
              "run_id": os.environ.get("GITHUB_RUN_ID")}

    def save():
        (output / "receipt.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")

    def run(label, argv, cwd, env=None):
        print(f"[{label}] {subprocess.list2cmdline(argv)}", flush=True)
        started = time.monotonic()
        cp = subprocess.run(argv, cwd=cwd, env=env, capture_output=True)
        for stream in ("stdout", "stderr"):
            (output / (label + "." + stream)).write_bytes(getattr(cp, stream))
        record["commands"].append({"label": label, "command": argv, "cwd": str(cwd),
                                   "exit": cp.returncode, "seconds": round(time.monotonic() - started, 3)})
        save()
        if cp.returncode:
            print((cp.stdout + cp.stderr).decode("utf-8", errors="replace")[-12000:], flush=True)
            cp.check_returncode()
        return cp.stdout.decode("utf-8").strip()

    try:
        for name, path, expected in [
            ("evidence", EVIDENCE, os.environ["GITHUB_SHA"]),
            ("canonical", CHECKER, os.environ["CANONICAL"]),
            ("formal", FORMAL, os.environ["FORMAL"]),
            ("mathlib", FORMAL / ".lake/packages/mathlib", os.environ["MATHLIB"]),
        ]:
            actual = run("git-" + name, ["git", "rev-parse", "HEAD"], path)
            record["commits"][name] = actual
            if actual != expected:
                raise ValueError(f"{name}: expected {expected}, found {actual}")
        version = run("lean-version", ["lean", "--version"], FORMAL)
        record["lean_version"] = version
        if LEAN_COMMIT not in version:
            raise ValueError(version)
        modules = [QR] if mode == "qr" else ORIGINALS
        for module, relative, expected in modules:
            source = EVIDENCE / relative
            actual = sha(source)
            record["sources"][relative] = actual
            if actual != expected:
                raise ValueError(f"{relative}: expected {expected}, found {actual}")
            if module in NAMES:
                public = re.findall(r"^(?:theorem|lemma) ([A-Za-z0-9_]+)", source.read_text(encoding="utf-8"), re.M)
                if sorted(public) != sorted(name.rsplit(".", 1)[-1] for name in NAMES[module]):
                    raise ValueError(f"{module}: audit names do not cover the source declarations {public}")
            staged_bytes, repair = stage_source(module, source)
            (stage / (module + ".lean")).write_bytes(staged_bytes)
            (output / (module + ".lean")).write_bytes(staged_bytes)
            record["staged_sources"][module] = hashlib.sha256(staged_bytes).hexdigest()
            if repair:
                record["derived_repairs"][module] = repair
                originals = output / "original-sources"
                originals.mkdir(exist_ok=True)
                shutil.copyfile(source, originals / (module + ".lean"))

        if mode == "originals":
            with (FORMAL / "lakefile.toml").open("a", encoding="utf-8") as config:
                for library in ["OMAStatements", "OMAReductions"]:
                    (FORMAL / library).mkdir(exist_ok=True)
                    config.write(f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\n'
                                 'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
            run("stage-canonical", ["lean", "--run", str(CHECKER / "tools/oma_stage.lean"),
                                    str(CHECKER), CANONICAL_MODULE, "--git"], FORMAL)
            # Retain the exact generated catalogue inputs before the first compilation.
            record["canonical_sources"] = {}
            for library in ["OMAStatements", "OMAReductions"]:
                for generated in sorted((FORMAL / library).rglob("*.lean")):
                    relative = generated.relative_to(FORMAL)
                    target = output / "canonical-sources" / relative
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(generated, target)
                    record["canonical_sources"][str(relative)] = sha(generated)
            save()
            run("build-canonical", ["lake", "build", CANONICAL_MODULE], FORMAL)

        search = run("lean-path", ["lake", "env", sys.executable, "-I", "-c",
                                  'import os; print(os.environ["LEAN_PATH"])'], FORMAL)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), *[
            str((FORMAL / item).resolve()) for item in search.split(os.pathsep) if item
        ]]))
        for module, _, _ in modules:
            flags = ["-DwarningAsError=true"] if module in NAMES else []
            run("compile-" + module, ["lean", "-j1", *flags, "-o", module + ".olean",
                                      module + ".lean"], stage, env)
            record["objects"][module] = sha(stage / (module + ".olean"))
            if module in NAMES:
                run("kernel-" + module, ["leanchecker", "--verbose", module], stage, env)
                audit_file = stage / ("Audit" + module + ".lean")
                names = NAMES[module]
                audit_file.write_text("import " + module + "\n\n/-! Axiom audit. -/\n\n" +
                                      "".join(f"#print axioms {name}\n" for name in names), encoding="utf-8")
                shutil.copyfile(audit_file, output / audit_file.name)
                audit = run("axioms-" + module, ["lean", "-j1", "-DwarningAsError=true",
                                                audit_file.name], stage, env)
                record["axioms"][module] = read_axioms(audit, names)
        record["status"] = "passed"
    except Exception as error:
        record["status"] = "failed"
        record["error"] = str(error)
        raise
    finally:
        save()


if __name__ == "__main__":
    replay(sys.argv[1])
