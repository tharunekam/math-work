"""Check the physical thirteen-color theorem against the pinned stock Lean and Mathlib revisions."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

root = Path.cwd()
evidence = root / "result"
evidence.mkdir(exist_ok=True)
formal = root / "formal"
native = Path(os.environ["GRAPH_LEAN_BIN"])
environment = dict(os.environ, PATH=str(native) + os.pathsep + os.environ["PATH"])

def run(name, command, cwd):
    argv = list(map(str, command))
    result = subprocess.run(argv, cwd=cwd, env=environment, capture_output=True)
    (evidence / (name + ".command")).write_text(subprocess.list2cmdline(argv) + "\n")
    (evidence / (name + ".stdout")).write_bytes(result.stdout)
    (evidence / (name + ".stderr")).write_bytes(result.stderr)
    (evidence / (name + ".exit")).write_text(str(result.returncode) + "\n")
    print(name, (result.stdout + result.stderr).decode("utf-8", "replace"), flush=True)
    result.check_returncode()
    return result.stdout

def revision(directory):
    return subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()

assert revision(root / "harness") == os.environ["GITHUB_SHA"]
assert revision(root / "worker") == "85bd415955218ddb32cb239b6564db29f03a4f6e"
assert revision(formal) == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert revision(formal / ".lake/packages/mathlib") == "0df444a360eaa60ab8c11dca51a86af692955474"
version = run("lean-version", [native/"lean.exe", "--version"], formal).decode().strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
lib = formal / ".lake/build/lib/lean"
lib.mkdir(parents=True, exist_ok=True)
original = root / "worker/research/math-fleet/workers/w9061618/research"
proofs = root / "harness/research/lefttosolve/Erdos19.erdos_19"
modules = ["E19Incidence", "E19Canonical", "E19MaskKey", "E19Transpose", "E19Unordered",
           "E19Packed", "E19FastPacked", "E19PaletteDecision", "E19PaletteJoin",
           "E19ColorTransport", "E19MaskTable", "E19PackedSound", "E19MappedFamily",
           "E19PaletteTransport", "E19PhysicalPalette"]
reports = []
for module in modules:
    folder = original
    if module == "E19PaletteTransport":
        folder = proofs / "palette-transport"
    if module == "E19PhysicalPalette":
        folder = proofs / "physical-palette-classification"
    src = (folder / (module + ".lean")).read_bytes()
    assert not re.search(rb"\b(?:sorry|sorryAx|admit|axiom|native_decide)\b", src)
    (formal / (module + ".lean")).write_bytes(src)
    (evidence / (module + ".lean")).write_bytes(src)
    audited = re.findall(rb"(?m)^#print axioms (\S+)", src)
    assert audited, module
    out = run(module, [native/"lake.exe", "env", native/"lean.exe", "-j1", "-DElab.async=false",
                       "-DwarningAsError=true", "--json", "-o", lib/(module + ".olean"), module + ".lean"], formal)
    messages = [json.loads(line) for line in out.splitlines() if line.strip()]
    assert len(messages) == len(audited) and not (evidence/(module+".stderr")).read_bytes()
    for expected, message in zip(audited, messages):
        expected = expected.decode()
        assert message["severity"] == "information"
        text = message["data"]
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text)
        assert text == f"'{expected}' does not depend on any axioms" or (
            match and match[1] == expected and set(match[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"})
    reports.append({"module": module, "source_sha256": hashlib.sha256(src).hexdigest(),
                    "olean_sha256": hashlib.sha256((lib/(module + ".olean")).read_bytes()).hexdigest(),
                    "audits": [m["data"] for m in messages], "exit": 0})
(evidence/"receipt.json").write_text(json.dumps({"checked_commit": os.environ["GITHUB_SHA"], "compiler": version,
    "worker": revision(root/"worker"), "formal": revision(formal), "mathlib": revision(formal/".lake/packages/mathlib"),
    "modules": reports}, indent=2) + "\n")
