"""Compare identical physical subproblems in two numerical generators with the unmodified Lean kernel."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

EXAMPLES = [32676235709899,31252873433959,15178990773347,8147239016071,14411965511863]
NODES = [7,38,97,226,381]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
HERE = Path(__file__).resolve().parent
RELATIVE = "proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.H3.lean"
SCOPED = "set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\n"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def run_case(compiler, label, folder, digest, receipt_dir):
    source = (folder / RELATIVE).read_bytes()
    if hashlib.sha256(source).hexdigest() != digest:
        raise ValueError("registered candidate changed")
    smoke = (folder / "ThreeBounds.lean").read_text()
    first = SCOPED + "def physicalHintExample1915"
    if first not in smoke:
        raise ValueError("missing shared theorem boundary")
    harness = smoke.split(first, 1)[0]
    names = []
    for word in EXAMPLES:
        matches = re.findall(r"checkedHints ⟨" + str(word) + r", \d+, 0x[0-9a-f]+⟩ \(by decide \+kernel\)", source.decode())
        if len(matches) != 1:
            raise ValueError(f"expected one checked entry for {word}")
        name = f"physicalReplay{word}"
        names.append("OMA.Erdos142.Omission." + name)
        harness += SCOPED + f"def {name} : ProvedWord := {matches[0]}\n#print axioms {names[-1]}\n"
    harness += "end OMA.Erdos142.Omission\n"
    out = receipt_dir / label
    out.mkdir(parents=True)
    (out / "Paired.lean").write_text(harness)
    command = [str(compiler), "-o", "Paired.olean", "Paired.lean"]
    start = time.monotonic()
    with (out / "compiler.log").open("wb") as log:
        try:
            code = subprocess.run(command, cwd=out, stdout=log, stderr=subprocess.STDOUT, timeout=1100).returncode
        except subprocess.TimeoutExpired:
            code = 124
    elapsed = time.monotonic() - start
    raw = (out / "compiler.log").read_bytes()
    output = raw.decode(errors="replace")
    declared = {}
    for name in names:
        pattern = r"^'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        matches = re.findall(pattern, output, re.M)
        if len(matches) == 1:
            declared[name] = sorted(s.strip() for s in matches[0].split(",") if s.strip())
    accepted = code == 0 and set(declared) == set(names) and all(set(xs) <= ALLOWED for xs in declared.values())
    result = {"variant": label, "utf8_sha256": digest, "harness_sha256": hashlib.sha256(harness.encode()).hexdigest(),
              "physical_words": EXAMPLES, "physical_nodes": NODES, "command": command, "exit": code,
              "seconds": round(elapsed, 3), "axioms": declared, "accepted": accepted,
              "stdout_sha256": hashlib.sha256(raw).hexdigest()}
    (out / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)
    if not accepted:
        print(output[-7000:], flush=True)
    return accepted


if __name__ == "__main__":
    compiler = Path(sys.argv[1]).resolve()
    out = Path("comparison")
    out.mkdir(exist_ok=True)
    version = subprocess.check_output([str(compiler), "--version"], text=True)
    if PIN not in version:
        raise ValueError(version)
    (out / "version.txt").write_text(version)
    # Both variants run even if a component has a real elaboration or resource failure.
    fast = run_case(compiler, "fixed-order-masks", HERE, "83b9e277262050e3c9718516169dcf55f6a956e03ac3a2acd6ef3fee45fae05e", out)
    prior = run_case(compiler, "degrees-per-leaf", HERE.parent / "complete-h3", "006aa6c7e0b4e547183e24493d34cc18e6f143d6586e24a76735588d659e0c1e", out)
    sys.exit(0 if fast and prior else 1)
