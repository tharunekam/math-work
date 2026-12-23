"""Check the registered H3 census reduction against the pinned stock Lean and Mathlib revisions."""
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
local = {"E19PaletteTransport": "palette-transport", "E19PhysicalPalette": "physical-palette-classification",
         "E19PhysicalCensus": "physical-census-reduction", "E19ArbitraryHole": "physical-census-reduction",
         "E19RegisteredPalette": "physical-census-reduction", "E19PhysicalTwelve": "physical-census-reduction",
         "E19ExactPaletteTable": "physical-census-reduction", "E19HolePaletteLower": "physical-census-reduction",
         "E19SpokeNormalization": "physical-census-reduction",
         "E19FreshMatching": "physical-census-reduction", "E19PhysicalMatchingExtension": "physical-census-reduction",
         "E19RegisteredFresh": "physical-census-reduction", "E19NineParent": "physical-census-reduction",
         "E19DisjointTriples": "physical-census-reduction", "E19PartialChild": "physical-census-reduction",
         "E19ExactPartialChildren": "physical-census-reduction", "E19PalettePigeonhole": "support-twelve-census-induction/sources"}
def source(name):
    return (proofs/local[name] if name in local else original)/(name+".lean")

upstream = root/"upstream"
statement_path = "reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.lean"
assert revision(upstream) == "8efba0fca298f311c7c560c3aeacd5af8a34b3cd"
upstream_bytes = (upstream/statement_path).read_bytes()
declaration = re.search(rb"(?ms)^def H3 : Prop :=.*?(?=\r?\n\r?\n/-- H4:)", upstream_bytes)
assert declaration, statement_path
copied = re.search(rb"(?ms)^def H3 : Prop :=.*?(?=\r?\n\r?\n/-- The exact registered)", source("E19RegisteredPalette").read_bytes())
assert copied and copied[0] == declaration[0]
statement_id = subprocess.check_output(["git", "-C", str(upstream), "rev-parse", "HEAD:" + statement_path], text=True).strip()
(evidence/"registered-input.json").write_text(json.dumps({"repository": "lefttosolve2/open-math-agents",
    "commit": revision(upstream), "path": statement_path, "git_blob": statement_id,
    "declaration_sha256": hashlib.sha256(declaration[0]).hexdigest()}, indent=2) + "\n")
modules = []
def visit(name):
    if name in modules:
        return
    for imported in re.findall(rb"(?m)^import (E19\w+)\s*$", source(name).read_bytes()):
        visit(imported.decode())
    modules.append(name)
visit("E19RegisteredPalette")
visit("E19PhysicalTwelve")
visit("E19SpokeNormalization")
visit("E19PhysicalMatchingExtension")
visit("E19RegisteredFresh")
visit("E19NineParent")
visit("E19ExactPartialChildren")
assert len(modules) == 46
hole = source("E19HolePaletteLower").read_bytes()
assert hashlib.sha1(b"blob " + str(len(hole)).encode() + b"\0" + hole).hexdigest() == "31658008a7cb5e9442ebb68bb86fc2248506305a"
standalone = root / "standalone-result" / "E19StandaloneInterface.lean"
shutil.copyfile(standalone, formal / standalone.name)
standalone_out = run("standalone-interface", [native/"lake.exe", "env", native/"lean.exe", "-j1",
                     "-DElab.async=false", "-DwarningAsError=true", "--json", standalone.name], formal)
messages = [json.loads(line) for line in standalone_out.splitlines() if line.strip()]
assert len(messages) == 1 and messages[0]["severity"] == "information"
report = re.fullmatch(r"'E19RegisteredPalette\.classified_H3' depends on axioms: \[([^\]]+)\]", messages[0]["data"])
assert report and set(report[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
assert not (evidence/"standalone-interface.stderr").read_bytes()
reports = []
for module in modules:
    folder = source(module).parent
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
