"""Type-check the identical symbolic proof before evaluating its closed finite goal."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("packet",type=Path)
p.add_argument("formal",type=Path)
p.add_argument("results",type=Path)
a=p.parse_args()
packet,formal,out=(d.resolve() for d in (a.packet,a.formal,a.results))
out.mkdir(parents=True,exist_ok=True)
spec=json.loads((packet/"manifest.json").read_bytes())
raw=(packet/Path(spec["path"]).name).read_bytes()
assert hashlib.sha256(raw).hexdigest()==spec["sha256"]
code=raw.decode("utf-8")
project,sep,tail=code.partition("\n")
assert project=="import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1" and sep
prefix,sep,suffix=tail.partition("namespace E19SmallTailComplete")
assert sep and "E19SmallTailH3.verified = true := by decide +kernel" in suffix
assert prefix.startswith("import Mathlib") and "OMAReductions" not in prefix
source=out/"Symbolic.lean"
source.write_text(prefix+
    "theorem all_ranks_given_finite (h : E19SmallTailH3.verified = true) : E19RegisteredPalette.H3 :=\n"+
    "  E19RegisteredFresh.exact_H3 (E19SmallTailH3.restorable h)\n"+
    "#print axioms all_ranks_given_finite\n")
command=["lake","env","lean",source.as_posix()]
(out/"symbolic.command").write_text(subprocess.list2cmdline(command)+"\n")
time0=time.monotonic()
with (out/"symbolic.stdout").open("wb") as stdout,(out/"symbolic.stderr").open("wb") as stderr:
    status=subprocess.run(command,cwd=formal,stdout=stdout,stderr=stderr).returncode
(out/"symbolic.exit").write_text(str(status)+"\n")
(out/"symbolic.seconds").write_text(str(time.monotonic()-time0)+"\n")
print((out/"symbolic.stdout").read_text(errors="replace")[-16000:],flush=True)
print((out/"symbolic.stderr").read_text(errors="replace")[-16000:],flush=True)
sys.exit(status)
