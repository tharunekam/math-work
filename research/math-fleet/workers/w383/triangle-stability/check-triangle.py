"""Replay cone rank, actual-orbit dyadic bands, and unlimited additive triangle excess."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess

root = Path.cwd()
formal = root / "formal"
source = root / "evidence" / os.environ["BRIDGE"]
results = root / "results"
allow = {"propext","Classical.choice","Quot.sound"}
checks = []
def run(args, filename):
    with (results / filename).open("wb") as out:
        code = subprocess.run(args, cwd=formal, stdout=out, stderr=subprocess.STDOUT).returncode
    output = (results / filename).read_text(errors="replace")
    print(output, flush=True)
    if code:
        raise SystemExit(code)
    return output

run(["lake","build","FormalConjectures.Other.Rule30"], "build.log")
for name in ["four-column/FourStrip","left-edge/LeftClocks","left-edge/LeftSpacing","left-edge/ClockExtension","left-edge/PrefixBound","four-column/seven/SevenWedge","triangle-stability/StabilityRank","triangle-stability/DyadicBand","triangle-stability/AnchorBand","triangle-stability/ConeSums","triangle-stability/BandCounting","triangle-stability/UniformTriangle","triangle-stability/RegisteredTriangle","left-edge/PrefixClocks","left-edge/AdaptiveClocks","left-edge/ClockSpacing","triangle-stability/logarithmic/ThreeWhite","triangle-stability/logarithmic/JumpCounts","triangle-stability/logarithmic/MarkerTally","triangle-stability/logarithmic/LogRows","triangle-stability/logarithmic/LogTriangle","triangle-stability/logarithmic/four-rows/FourRowCharge","triangle-stability/logarithmic/four-rows/FourRowSums","triangle-stability/logarithmic/four-rows/SingleRowDefects","triangle-stability/logarithmic/four-rows/FourRowPeak","triangle-stability/logarithmic/four-rows/ThreeRowPeak","triangle-stability/asymptotic/DyadicRate","triangle-stability/asymptotic/EventualRate"]:
    path = source / (name+".lean")
    local = formal / path.name
    shutil.copyfile(path,local)
    shutil.copyfile(path,results/path.name)
    args = ["lake","env","lean","-j1","-DwarningAsError=true","-o",".lake/build/lib/lean/"+path.stem+".olean",path.name]
    output = run(args,path.stem+".log")
    expected = re.findall(r"^#print axioms (\S+)\s*$",path.read_text(),re.M)
    found = re.findall(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",output)
    assert expected and [n for n,_ in found] == expected
    assert all(not a or set(a.split(", ")) <= allow for _,a in found)
    assert "error:" not in output and "warning:" not in output
    checks.append({"source":name+".lean","sha256":hashlib.sha256(path.read_bytes()).hexdigest(),"command":args,"exit":0,"stdout":output})
    (results/(path.stem+".receipt.json")).write_text(json.dumps({"commit":os.environ["GITHUB_SHA"],"lean":(results/"lean-version.txt").read_text().strip(),"canonical":os.environ["CANONICAL"],"formal":os.environ["FORMAL"],**checks[-1]},indent=2)+"\n")
    if path.stem=="LogTriangle":
        (results/"log-triangle-receipt.json").write_text(json.dumps(checks,indent=2)+"\n")
    if path.stem=="RegisteredTriangle":
        (results/"uniform-triangle-receipt.json").write_text(json.dumps(checks,indent=2)+"\n")
(results/"receipt.json").write_text(json.dumps({"commit":os.environ["GITHUB_SHA"],"canonical":os.environ["CANONICAL"],
    "formal":os.environ["FORMAL"],"lean":(results/"lean-version.txt").read_text().strip(),"checks":checks,
    "scope":"Uniform explicit thresholds and the logarithmic-scale inequality for white counts in the moving triangle. The center-frequency prize remains open."},indent=2)+"\n")
