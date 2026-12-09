"""Compile each independent Wilson result with the pinned native Lean, preserving failures too."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

root = Path.cwd()
formal = root / "formal"
results = root / "results"
worker_dir = "research/math-fleet/workers/w9061635/verification/record-upper-bounds"
source = root / "worker" / worker_dir
objects = formal / ".lake/build/lib/lean"
objects.mkdir(parents=True, exist_ok=True)
results.mkdir(parents=True, exist_ok=True)
table = "extended-table"
jacobi = table + "/jacobi"
extreme = table + "/extreme-neighbours"
strong = table + "/strong-floors"
algebra = [
    ("CoveredPredecessor", jacobi, []),
    ("SpareFactors", "crt", []),
    ("PairExcess", "crt", ["SpareFactors"]),
    ("MultiplierCover", jacobi, ["CoveredPredecessor"]),
    ("FixedCover3", jacobi, ["MultiplierCover"]),
    ("FixedCover15", jacobi, ["MultiplierCover"]),
    ("FixedCover105", jacobi, ["MultiplierCover"]),
    ("FixedCover1155", jacobi, ["MultiplierCover"]),
    ("FixedCover15015", jacobi, ["MultiplierCover"]),
    ("UniformPrimePrefix", jacobi, ["FixedCover15015"]),
    ("OneSidedBlocks", jacobi, []),
    ("PrimeFractionApproximation", jacobi, []),
    ("PrimeMassCharacter", jacobi, []),
    ("RationalFiber", jacobi, ["OneSidedBlocks"]),
    ("ForwardSum", jacobi, ["RationalFiber", "PrimeFractionApproximation"]),
    ("ForwardDenominator", jacobi, ["ForwardSum"]),
    ("BoundedMultiplier", jacobi, ["ForwardDenominator"]),
    ("AsymptoticRecords", jacobi, ["CoveredPredecessor", "PrimeMassCharacter", "BoundedMultiplier"]),
]
finite = [
    ("RefinedHigherWitnesses", table, []),
    ("ExplicitRecordUpper", "", []),
    ("ExplicitNext26", "", []),
    ("HigherWitnessCriterion", "", []),
    ("Wilson25NumericCore", "", []),
    ("Wilson26NumericCore", "", []),
    ("Level25Canonical", "", ["Wilson25NumericCore", "ExplicitRecordUpper"]),
    ("Level26Canonical", "", ["Wilson26NumericCore", "ExplicitRecordUpper"]),
    ("ExactHigherWitnesses", table, []),
    ("PrimeWindows", "crt", []),
    ("HigherPrimeFloors", table, ["PrimeWindows"]),
    ("ResidualSieve", "crt", ["PrimeWindows"]),
    ("SparseSideWindows", extreme, ["PrimeWindows"]),
    ("AdjacentCutoffTable", extreme, ["SparseSideWindows"]),
    ("MaxSideLevel25", extreme, ["AdjacentCutoffTable"]),
    ("OddSideLevel26", extreme, ["AdjacentCutoffTable"]),
    ("OddSideLevel29", extreme, ["AdjacentCutoffTable"]),
    ("OddSideLevel33", extreme, ["AdjacentCutoffTable"]),
    ("Odd22Level34", extreme, ["SparseSideWindows"]),
    ("FiniteWindows", table, ["ExactHigherWitnesses", "ResidualSieve", "HigherPrimeFloors"]),
    ("SortedWindow", strong, ["PrimeWindows"]),
]
for ratio in (2, 4):
    for k in range(25, 36):
        finite.append((f"SortedFloor{k}x{ratio}", strong, ["SortedWindow"]))
prefix = [
    ("PrimeWindows", "crt", []),
    ("PrimePrefixCompletion", "level27-arithmetic", ["PrimeWindows"]),
    ("PronicSubsetSum", "level27-arithmetic", []),
    ("SortedWindow", strong, ["PrimeWindows"]),
    ("ShortJumpWindows", strong, ["SortedWindow"]),
    ("ExactHigherWitnesses", table, []),
    ("RefinedHigherWitnesses", table, []),
    ("ExactLevelsInWindows", table, ["PrimeWindows", "ExactHigherWitnesses", "RefinedHigherWitnesses", "ShortJumpWindows"]),
]
crt_check = [
    ("ShortGap", "w47", []),
    ("PrimeCuts", "crt", []),
    ("ShortPrimeProduct", "crt", ["ShortGap", "PrimeCuts"]),
    ("OddSupport", "crt", ["ShortPrimeProduct"]),
    ("OrderedSteps", "crt", ["PrimeCuts"]),
    ("FixedPrimeSupport", "crt", ["OrderedSteps"]),
    ("ThreeSpacing", "crt", []),
    ("TwoThreeSupport", "crt", ["OrderedSteps", "ThreeSpacing"]),
    ("PrimeWindows", "crt", []),
    ("PrimePrefixCompletion", "level27-arithmetic", ["PrimeWindows"]),
    ("PronicSubsetSum", "level27-arithmetic", []),
    ("PronicHalfSums", "level27-arithmetic", ["PronicSubsetSum"]),
    ("PronicRangeTree", "level27-arithmetic", ["PronicHalfSums"]),
    ("PronicBalancedCheck", "level27-arithmetic", ["PronicRangeTree"]),
    ("ResidualCountCertificate", "level27-arithmetic", ["PrimePrefixCompletion"]),
    ("PrunedPrefixLists", "level27-arithmetic", []),
    ("PrefixClassCoverage", "level27-arithmetic", ["PrunedPrefixLists", "PrimePrefixCompletion"]),
    ("PrefixPilotCore", "level27-arithmetic/kernel-pilot", []),
    ("TrialCountSound", "level27-arithmetic/kernel-pilot", ["PrefixPilotCore"]),
    ("ExecutableClassSound", "level27-arithmetic/kernel-pilot", ["TrialCountSound", "PronicBalancedCheck"]),
    ("FirstCrossing", "crt", ["OddSupport"]),
    ("LocalCyclicRank", "crt", []),
    ("LocalCyclicBuckets", "crt", ["LocalCyclicRank"]),
    ("LocalTotientSupport", "crt", ["FixedPrimeSupport", "LocalCyclicBuckets"]),
    ("PrimeExcess", "crt", ["LocalTotientSupport", "PrimeWindows"]),
    ("RefinedHigherWitnesses", table, []),
    ("ExpandedHigherWitnesses", table, ["RefinedHigherWitnesses"]),
]

reflection = [
    ("PrimeWindows", "crt", []),
    ("PrimePrefixCompletion", "level27-arithmetic", ["PrimeWindows"]),
    ("FlexiblePrefixCompletion", "level27-arithmetic", ["PrimePrefixCompletion"]),
    ("PronicSubsetSum", "level27-arithmetic", []),
    ("PronicHalfSums", "level27-arithmetic", ["PronicSubsetSum"]),
    ("PronicRangeTree", "level27-arithmetic", ["PronicHalfSums"]),
    ("PronicBalancedCheck", "level27-arithmetic", ["PronicRangeTree"]),
    ("ResidualCountCertificate", "level27-arithmetic", ["PrimePrefixCompletion"]),
    ("PrunedPrefixLists", "level27-arithmetic", []),
    ("PrefixClassCoverage", "level27-arithmetic", ["PrunedPrefixLists", "PrimePrefixCompletion"]),
    ("FlexiblePrefixClassCoverage", "level27-arithmetic", ["PrunedPrefixLists", "FlexiblePrefixCompletion"]),
    ("PrefixPilotCore", "level27-arithmetic/kernel-pilot", []),
    ("TrialCountSound", "level27-arithmetic/kernel-pilot", ["PrefixPilotCore"]),
    ("ExecutableClassSound", "level27-arithmetic/kernel-pilot", ["TrialCountSound", "PronicBalancedCheck"]),
    ("PrefixCertificateCore", "level27-arithmetic/kernel-pilot", ["PrefixPilotCore"]),
    ("PrefixCertificateSound", "level27-arithmetic/kernel-pilot", ["PrefixCertificateCore", "ExecutableClassSound"]),
]
repair = algebra + reflection + [
    ("SixPrimeMultiplierTable", jacobi, []),
    ("FixedCover255255", jacobi, ["MultiplierCover", "SixPrimeMultiplierTable"]),
    ("UniformSixPrimePrefix", jacobi, ["FixedCover255255"]),
]

lane = os.environ["MATH_LANE"]
modules = {"finite": finite, "algebra": algebra, "prefix": prefix, "crt": crt_check, "repair": repair}[lane]
expected_axioms = {"propext", "Classical.choice", "Quot.sound"}
records = {}
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save():
    (results/"component-verdicts.json").write_text(json.dumps(records,indent=2)+"\n", encoding="utf-8")
def preserve(module):
    # A real compiler result is the only event that creates a branch checkpoint.
    evidence = root / "evidence"
    rel = Path(worker_dir)/"extended-table"/"native-receipts"/os.environ["GITHUB_RUN_ID"]/lane
    dest = evidence/rel
    dest.mkdir(parents=True,exist_ok=True)
    for path in [results/(module+".log"),results/"component-verdicts.json",results/"lean-version.txt"]:
        if path.exists():
            shutil.copyfile(path,dest/path.name)
    run = lambda *cmd,check=True: subprocess.run(cmd,cwd=evidence,check=check,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    run("git","add","--",rel.as_posix())
    if run("git","diff","--cached","--quiet",check=False).returncode==0: return
    run("git","commit","-m",f"A059958: preserve {module} native {records[module]['status']} verdict and raw compiler output")
    for _ in range(4):
        if run("git","pull","--rebase","--no-tags","origin","research/math-fleet/w9061635",check=False).returncode==0:
            if run("git","push","origin","HEAD:refs/heads/research/math-fleet/w9061635",check=False).returncode==0: return
        time.sleep(1)
    print("Checkpoint push failed; all local result bytes are still retained for the final artifact.",flush=True)
for name,folder,deps in modules:
    blocked = [dep for dep in deps if records[dep]["status"]!="passed"]
    if blocked:
        records[name]={"status":"blocked","dependencies":blocked}
        save()
        continue
    src = source/folder/(name+".lean")
    if folder=="w47":
        src = root/"gap/research/math-fleet/workers/w47/runs/wilson-crt-spacing"/(name+".lean")
    shutil.copyfile(src,formal/src.name)
    obj = objects/(name+".olean")
    cmd=["lake","env","lean","-j1","-DElab.async=false","-M6500","-DwarningAsError=true",
         "-o",obj.relative_to(formal).as_posix(),src.name]
    when=time.monotonic()
    timed_out = False
    try:
        cp = subprocess.run(cmd, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=int(os.environ.get("MATH_MODULE_TIMEOUT_SECONDS", "1800")))
        exit_code, output = cp.returncode, cp.stdout
    except subprocess.TimeoutExpired as failure:
        timed_out = True
        exit_code, output = None, failure.stdout or b""
    log=results/(name+".log")
    log.write_bytes(output)
    out=output.decode("utf-8",errors="replace")
    print(name, out, flush=True)
    reports=re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms",out)
    axioms={a.strip() for r in reports for a in r.split(",") if a.strip()}
    count=sum(line.startswith("#print axioms ") for line in src.read_text(encoding="utf-8").splitlines())
    ok=exit_code==0 and obj.is_file() and len(reports)==count and (count>0 or name in {"PrefixPilotCore", "PrefixCertificateCore"}) and axioms<=expected_axioms
    records[name]={"status":"passed" if ok else "timed_out" if timed_out else "failed","command":cmd,"exit":exit_code,"timed_out":timed_out,
      "math_work_source":os.environ["MATH_SOURCE_PIN"],"upstream":os.environ["CANONICAL_PIN"],
      "lean":(results/"lean-version.txt").read_text(encoding="utf-8").strip(),"source_sha256":sha(src),
      "stdout_sha256":sha(log),"seconds":round(time.monotonic()-when,3),
      "expected_axiom_reports":count,"actual_axiom_reports":len(reports),"axioms":sorted(axioms),
      "object_sha256":sha(obj) if obj.is_file() else None}
    save()
    print(name,records[name],flush=True)
    preserve(name)
preserve(modules[-1][0])
if any(row["status"]!="passed" for row in records.values()):
    raise SystemExit(1)
