#!/usr/bin/env python3
"""Build the stronger necessary-divisor-of-sigma variant on an assembled W84 backend."""
import argparse
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, help="combined baseline project directory")
parser.add_argument("destination", type=Path, help="separate output project directory")
args = parser.parse_args()
source = args.source.resolve()
dest = args.destination.resolve()
if source == dest or source in dest.parents:
    parser.error("supply an independent output project directory")
here = Path(__file__).resolve().parent
dest.mkdir(parents=True, exist_ok=True)
out = dest / "W9061584"
out.mkdir(exist_ok=True)
for p in source.glob("*.lean"):
    shutil.copyfile(p, dest / p.name)
for p in (source / "W9061584").glob("*.lean"):
    shutil.copyfile(p, out / p.name)

def replace_once(text, before, after):
    if text.count(before) != 1:
        raise ValueError("unexpected W84 source definition: " + before[:80])
    return text.replace(before, after)

for name in ("TwoData.lean","TwoBudget.lean"):
    shutil.copyfile(here / name,out / name)
for name in ("Evaluator.lean","Shard.lean"):
    p = out / name
    text = p.read_text()
    if name == "Evaluator.lean":
        text = replace_once(text,"import W9061584.SearchData","import W9061584.SearchData\nimport W9061584.TwoData")
    text = replace_once(text,"let modl := s/g","let modl := liftedSigma a s g (primeAt i) (m+1) top / g")
    p.write_text(text)
p = out / "VerifySound.lean"
text = replace_once(p.read_text(),"import W9061584.CRTSound","import W9061584.TwoBudget")
text = replace_once(text,"have hc := crtCheck_hit ds'","have hc := crtCheck_hit_two ds'")
text = replace_once(text,"hdg hr ht hsig htail","hdg hr ht hsig htail tail")
p.write_text(text)
subprocess.run(["node",here.parent / "build-shards.mjs",out,"400","--all-witnesses","--stride","--two-budget"],
               check=True)
