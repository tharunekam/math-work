"""Check the repaired omission declarations and the five actual physical cores with pinned Lean."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
OUT = Path("kernel-repair").resolve()
OUT.mkdir(exist_ok=True)
LEAN = Path(sys.argv[1]).resolve()
CASE = json.loads((HERE / "stock-case.json").read_text())
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SCOPED = "set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\n"
NAMESPACE = "OMA.Erdos142.Omission."
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
WORDS = [32676235709899,31252873433959,15178990773347,8147239016071,14411965511863]
NODES = [7,38,97,226,381]
version = subprocess.check_output([str(LEAN), "--version"], text=True)
assert PIN in version
(OUT / "lean-version.txt").write_text(version)
source = (HERE / CASE["path"]).read_bytes()
assert hashlib.sha256(source).hexdigest() == CASE["sha256"]
source = source.decode()
smoke = (HERE / "ThreeBounds.lean").read_text()
helpers = ["positive_of_witness","packing_lower_bound","split_lower_bound","visible_sound",
           "verify_sound","physical_row","wordSite_eq","wordRow_eq","wordAvailable_eq",
           "readHints","realizeHints","hintedSound"]
base = smoke.split(SCOPED + "def physicalHintExample1915", 1)
assert len(base) == 2
assert "Bool.and_eq_true.mp" not in base[0]
assert not re.search(r"\buniverse\b",base[0])
prefix = "\n".join(line for line in base[0].split("\n") if not line.startswith("#print axioms "))
end = "end OMA.Erdos142.Omission\n"

def run(name, input_file, expected_names, seconds):
    folder = OUT / name
    folder.mkdir(exist_ok=True)
    lean_path = folder / "Case.lean"
    lean_path.write_text(input_file)
    command = [str(LEAN), "-o", "Case.olean", "Case.lean"]
    started = time.monotonic()
    with (folder / "compiler.log").open("wb") as out:
        try:
            code = subprocess.run(command, cwd=folder, stdout=out, stderr=subprocess.STDOUT,
                                  timeout=seconds).returncode
        except subprocess.TimeoutExpired:
            code = 124
    elapsed = time.monotonic() - started
    raw = (folder / "compiler.log").read_bytes()
    content = raw.decode(errors="replace")
    lines = content.splitlines()
    for i, line in enumerate(lines):
        if re.search(r": error(?:\(|:)|declaration uses .sorry.", line):
            print("COMPILER_DIAGNOSTIC",name,"\n"+"\n".join(lines[i:i+18]),flush=True)
    axioms = {}
    for n in expected_names:
        full = NAMESPACE + n
        pattern = r"^'" + re.escape(full) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        found = re.findall(pattern, content, re.M)
        if len(found) == 1:
            axioms[full] = [t.strip() for t in found[0].split(",") if t.strip()]
    passed = code == 0 and len(axioms) == len(expected_names) and all(set(deps)<=ALLOWED for deps in axioms.values())
    record = {"name":name,"source_blob":CASE["blob"],"candidate_sha256":CASE["sha256"],
              "harness_sha256":hashlib.sha256(input_file.encode()).hexdigest(),"exit":code,
              "seconds":round(elapsed,3),"axes":axioms,"accepted":passed,
              "stdout_sha256":hashlib.sha256(raw).hexdigest(),"command":command,"version":version.strip()}
    (folder / "receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print("KERNEL_REPAIR_RESULT",json.dumps(record),flush=True)
    return passed

if sys.argv[2] == "helpers":
    text = prefix + "".join("#print axioms "+NAMESPACE+n+"\n" for n in helpers)+end
    sys.exit(0 if run("general-lemmas",text,helpers,300) else 1)

if sys.argv[2] != "physical":
    raise ValueError("unknown target")
prior = json.loads((OUT/"general-lemmas"/"receipt.json").read_text())
assert prior["accepted"]
defs = []
names = []
for word, nodes in zip(WORDS, NODES):
    expr = re.findall(r"checkedHints ⟨"+str(word)+r", \d+, 0x[0-9a-f]+⟩ \(by decide \+kernel\)", source)
    assert len(expr)==1
    n = "physicalReplay"+str(word)
    names.append(n)
    defs.append(SCOPED + "def "+n+" : ProvedWord := "+expr[0]+"\n#print axioms "+NAMESPACE+n+"\n")
text = prefix + "".join(defs) + end
sys.exit(0 if run("five-physical-cores",text,names,1400) else 1)
