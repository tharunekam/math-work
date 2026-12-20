"""Run one closed kernel obligation, with the stock 1800-second time budget."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

root = Path.cwd()
folder = root / "work/research/lefttosolve/Erdos19.erdos_19/v3-physical-packet"
formal = root / "formal"
receipt = root / "receipt"
receipt.mkdir(exist_ok=True)
source = (folder / "E19V3Contract.lean").read_bytes()
assert hashlib.sha256(source).hexdigest() == "d11a1549e8851cec1837db9aeebac9860b25a3b017679798666daa52b54c3918"
text = source.decode()
marker = "\nnamespace E19V3FixedBanks\n\nset_option maxRecDepth 240000 in"
assert text.count(marker) == 1
body = text[:text.index(marker)]
names = {"six":"generalSix","seven":"crossedSeven","eight":"tripleEight","nine":"nonmatchingNine"}
name = sys.argv[1]
if name == "all":
    selected = text
    targets = [f"E19V3FixedBanks.{k}_painted" for k in names] + ["E19V3FixedCoverage.all_regular","E19V3FixedCoverage.six_complete"]
elif name == "regular":
    target = "E19V3FixedCoverage.all_regular"
    selected = body + "\nnamespace E19V3FixedCoverage\nset_option maxRecDepth 240000 in\nset_option maxHeartbeats 0 in\ntheorem all_regular : regularity = true := by decide +kernel\nend E19V3FixedCoverage\n#print axioms E19V3FixedCoverage.all_regular\n"
    targets = [target]
else:
    assert name in names
    target = f"E19V3FixedBanks.{name}_painted"
    selected = body + f"""
namespace E19V3FixedBanks
set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem {name}_painted : Painted {names[name]} := {name}_of (by decide +kernel)
end E19V3FixedBanks
#print axioms {target}
"""
    targets = [target]
assert re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide)\b", selected) is None
(formal / "V3Check.lean").write_text(selected,encoding="utf-8",newline="\n")
cmd = ["lake","env","lean","-j1","-DElab.async=false","-DwarningAsError=true","--json","-o","V3Check.olean","V3Check.lean"]
(receipt/"command.json").write_text(json.dumps(cmd)+"\n")
(receipt/"version.txt").write_bytes(subprocess.check_output(["lake","env","lean","--version"],cwd=formal))
start = time.monotonic()
try:
    completed = subprocess.run(cmd,cwd=formal,capture_output=True,timeout=1800)
    status,stdout,stderr = completed.returncode,completed.stdout,completed.stderr
except subprocess.TimeoutExpired as failure:
    status,stdout,stderr = 124,failure.stdout or b"",failure.stderr or b""
(receipt/"stdout.jsonl").write_bytes(stdout)
(receipt/"stderr").write_bytes(stderr)
(receipt/"exit").write_text(str(status)+"\n")
info = {"working_commit":os.environ["GITHUB_SHA"],"check":name,"compiler_source_sha256":hashlib.sha256(selected.encode()).hexdigest(),"elapsed_seconds":round(time.monotonic()-start,3),"exit":status}
(receipt/"timing.json").write_text(json.dumps(info,indent=2)+"\n")
print(json.dumps(info),stdout[-4000:].decode("utf-8","replace"),stderr[-1000:].decode("utf-8","replace"),flush=True)
assert status == 0 and not stderr
messages = [json.loads(s) for s in stdout.splitlines()]
assert len(messages) == len(targets)
for r, target in zip(messages,targets):
    assert r["severity"] == "information"
    label = "'" + target + "'"
    match = re.fullmatch(re.escape(label) + r" depends on axioms: \[([^\]]+)\]", r["data"])
    assert r["data"] == label + " does not depend on any axioms" or (match and set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"})
