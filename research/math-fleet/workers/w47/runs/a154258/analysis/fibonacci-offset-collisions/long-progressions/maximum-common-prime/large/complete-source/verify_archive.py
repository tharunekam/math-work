"""Check the complete A154258 sharp-progression source archive in a clean Lean module directory."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--archive", type=Path, required=True)
parser.add_argument("--formal", type=Path, required=True)
parser.add_argument("--out", type=Path, required=True)
parser.add_argument("--lean", default="lean")
args = parser.parse_args()
expected_archive = "52171c9cec67be15d8e6f4b650c1f1ebfc6e29aef4d0a841e7bcacd0b3cdcba9"
formal_pin = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib_pin = "0df444a360eaa60ab8c11dca51a86af692955474"
lean_pin = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
formal = args.formal.resolve()
out = args.out.resolve()
modules = out / "modules"
receipts = out / "receipts"
modules.mkdir(parents=True, exist_ok=True)
receipts.mkdir(parents=True, exist_ok=True)
if any(modules.glob("*.olean")):
    raise SystemExit("Please give --out a clean module directory.")
def head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
assert head(formal) == formal_pin
assert head(formal / ".lake/packages/mathlib") == mathlib_pin
with args.archive.open("rb") as stream:
    assert hashlib.file_digest(stream, "sha256").hexdigest() == expected_archive
version = subprocess.check_output([args.lean, "--version"], text=True).strip()
assert "4.33.1," in version and lean_pin in version
texts = {}
with ZipFile(args.archive) as archive:
    manifest = json.loads(archive.read("source-map.json"))
    assert len(manifest) == 218
    for name, origin in manifest.items():
        assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name)
        source = archive.read("lean/" + name + ".lean")
        assert hashlib.sha256(source).hexdigest() == origin["sha256"]
        assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b", source), name
        (modules / (name + ".lean")).write_bytes(source)
        texts[name] = source.decode("utf-8")
dependencies = {}
for name, source in texts.items():
    declarations = re.findall(r"^(?:(?:public|private|meta|all) )*import\s+([A-Za-z][\w.]*)", source, re.M)
    for imported in declarations:
        assert imported in texts or imported.split(".")[0] in {"Mathlib", "Init", "Std", "Lean"}, (name, imported)
    dependencies[name] = sorted(set(declarations) & texts.keys())
closure = set()
def add_dependencies(name):
    if name not in closure:
        closure.add(name)
        for dependency in dependencies[name]:
            add_dependencies(dependency)
add_dependencies("MaximumOddInputProgression")
assert closure == set(texts)
paths = [modules, formal / ".lake/build/lib/lean"]
paths.extend(p / ".lake/build/lib/lean" for p in sorted((formal / ".lake/packages").iterdir()) if p.is_dir())
environment = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1")
all_printed = {}
for name in TopologicalSorter(dependencies).static_order():
    command = [args.lean, "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
    result = subprocess.run(command, cwd=modules, env=environment, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    printed = {theorem: [a.strip() for a in used.split(",") if a.strip()]
               for theorem, used in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", result.stdout, re.S)}
    record = {"module": name, "source_sha256": manifest[name]["sha256"], "source_origin": manifest[name]["source"],
              "lean": version, "command": command, "workdir": str(modules), "stdout": result.stdout,
              "exit": result.returncode, "axioms": printed}
    (receipts / (name + ".json")).write_text(json.dumps(record, indent=2) + "\n")
    print(name, result.returncode, flush=True)
    if result.returncode:
        raise SystemExit(result.stdout)
    for declaration in re.findall(r"^#print axioms\s+([\w.]+)\s*$", texts[name], re.M):
        matches = [a for n, a in printed.items() if n == declaration or n.rsplit(".", 1)[-1] == declaration]
        assert len(matches) == 1 and set(matches[0]) <= allowed_axioms, (name, declaration, matches)
    assert all(set(axioms) <= allowed_axioms for axioms in printed.values())
    all_printed.update(printed)
prefix = "A154258.MaximumCommonPrime.Positive."
targets = [prefix + x for x in ["no_seven", "no_seven_with_fixed_summand", "maximum_positive_length",
                                "maximum_original_length", "maximum_common_odd_prime_length",
                                "six_odd_inputs", "maximum_odd_input_length"]]
assert all(t in all_printed for t in targets)
summary = {"archive_sha256": expected_archive, "formal_conjectures": formal_pin, "mathlib": mathlib_pin,
           "lean": version, "modules": len(manifest), "targets": {t: all_printed[t] for t in targets}, "exit": 0}
(out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary))
