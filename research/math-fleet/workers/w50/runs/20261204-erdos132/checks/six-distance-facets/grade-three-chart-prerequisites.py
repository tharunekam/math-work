"""Check the three standard-library frontiers that blocked the native twelve-site chart."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

packet = Path(__file__).resolve().parent
finite = packet.parents[1] / "finite"
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
work = out / "objects"
work.mkdir(exist_ok=True)
sources = [
    (finite, "ReflectedSparseCore"), (finite, "ReflectedGramCore"), (packet, "PackedSubword"),
    (packet, "SixPinRuleCore"), (packet, "SixPinRuleCensus"), (packet, "SixPinClique"),
    (packet, "SixPinPairCensus"), (packet, "SixPinReadout"), (packet, "UncappedSevenFinish"),
    (packet, "UncappedObserverRegistration"), (packet, "UncappedFrequencyBudget"),
    (packet, "UncappedObserverBudget"),
]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
targets = {"SixPinRuleCensus": "Erdos132.SixPinRules.SingleBank.classifies",
           "SixPinReadout": "Erdos132.SixPinReadout.read_pair",
           "UncappedObserverBudget": "Erdos132.UncappedObserverRegistration.paid_exhausted"}
report = {"compiler": version, "commit": subprocess.check_output(
    ["git", "rev-parse", "HEAD"], text=True).strip(), "modules": {}}
names = {n for _, n in sources}
for directory, name in sources:
    path = directory / (name + ".lean")
    source = path.read_bytes()
    imports = [n for n in re.findall(rb"^(?:public )?import (\S+)", source, re.M)
               if n.decode() in names]
    unmet = [n.decode() for n in imports if not report["modules"][n.decode()]["accepted"]]
    if unmet:
        report["modules"][name] = {"accepted": False, "blocked": unmet}
        continue
    shutil.copyfile(path, work / path.name)
    command = ["lean", "-j1", "-s", "65536", "-o", name + ".olean", path.name]
    process = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
    output = process.stdout.decode("utf-8", errors="replace")
    print(name, output, flush=True)
    (out / (name + ".log")).write_bytes(process.stdout)
    axioms = dict(re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                             output, re.M))
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    good = (process.returncode == 0 and "warning:" not in output and "sorryAx" not in output
            and all({v.strip() for v in listed.split(",") if v.strip()} <= allowed for listed in axioms.values())
            and (name not in targets or targets[name] in axioms))
    record = {"accepted": good, "source_sha256": sha256(source).hexdigest(), "command": command,
              "exit_status": process.returncode, "stdout_sha256": sha256(process.stdout).hexdigest(),
              "axioms": axioms}
    if good:
        record["object_sha256"] = sha256((work / (name + ".olean")).read_bytes()).hexdigest()
    report["modules"][name] = record
(out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
sys.exit(0 if all(m["accepted"] for m in report["modules"].values()) else 1)
