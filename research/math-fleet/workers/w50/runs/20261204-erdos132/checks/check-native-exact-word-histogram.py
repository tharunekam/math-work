"""Verify every literal canonical rare count and the five exact frequencies."""
import concurrent.futures
import csv
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
workspace = Path(os.environ["GITHUB_WORKSPACE"])
prefix = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
source = workspace / "evidence" / prefix
tables = source / "receipts/thirteen-word-orbits"
corpus = workspace / "enumeration"
stage = workspace / "stage"
stage.mkdir()
os.environ["LEAN_PATH"] = os.pathsep.join([str(stage), str(corpus)])


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_table(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def write(name, lines):
    (stage / (name + ".lean")).write_bytes(("\n".join(lines) + "\n").encode("utf-8"))


def grade(name):
    command = ["lean", "-j1", "-o", name + ".olean", name + ".lean"]
    result = subprocess.run(command, cwd=stage, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    raw = result.stdout.replace(b"\r\n", b"\n")
    (stage / (name + ".log")).write_bytes(raw)
    output = raw.decode("utf-8")
    print("+ " + " ".join(command) + "\n" + digest(stage / (name + ".lean")) + "  " + name + ".lean\n" + output +
          "exit=" + str(result.returncode), flush=True)
    result.check_returncode()
    if "depends on axioms:" not in output and "does not depend on any axioms" not in output:
        raise RuntimeError("missing declaration receipt for " + name)
    subprocess.run([sys.executable, str(source / "checks/audit_lean_log.py"), name + ".lean",
                    name + ".log"], cwd=stage, check=True)


def independent(names):
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        list(pool.map(grade, names))


subprocess.run(["lean", "--version"], check=True)
for line in (corpus / "SHA256SUMS").read_text(encoding="ascii").splitlines():
    sha, filename = line.split("  ", 1)
    path = corpus / filename
    if path.parent != corpus or digest(path) != sha:
        raise ValueError("census artifact content mismatch: " + filename)

reps = read_table(tables / "representatives.tsv")
maps = sum((read_table(tables / f"maps-{i}.tsv") for i in range(5)), [])
if [int(row["word_index"]) for row in maps] != list(range(10099)):
    raise ValueError("Wrong input indices")
expected = [int(reps[int(row["orbit"])]["rare"]) for row in maps]
histogram = [expected.count(r) for r in range(3, 8)]
if histogram != [4595,4997,495,3,9]:
    raise ValueError("Unexpected numerical cross-check")
shutil.copyfile(source / "finite/CensusHistogram.lean", stage / "CensusHistogram.lean")
grade("CensusHistogram")
block_names = []
block_counts = []

def lean_list(values):
    return "[" + ",".join(map(str, values)) + "]"

for start in range(0,len(expected),32):
    values = expected[start:start+32]
    idx = start//32
    original = f"WordFrequency{idx:03d}"
    name = f"ExactHistogramBlock{idx:03d}"
    block_names.append(name)
    bins = [values.count(r) for r in range(3,8)]
    block_counts.append(bins)
    lines = ["import "+original, "import CensusHistogram",
             "namespace Erdos132.CensusHistogram", "namespace "+name, "open Erdos132.WordFrequency",
             "open Erdos132.ExtensionCensus (rareCount)", "set_option maxHeartbeats 16000000",
             "set_option maxRecDepth 60000",
             "theorem literal_counts : "+original+".words.map (rareCount 13 8)="+lean_list(values)+" := by",
             "  have exactCounts : "+original+".words.map fastOctal="+lean_list(values)+" := by decide +kernel",
             "  exact (map_fast "+original+".words).trans exactCounts"]
    for r,value in enumerate(bins,3):
        lines += [f"theorem r{r} : hits {r} {original}.words={value} := by",
                  "  unfold hits", "  rw [literal_counts]", "  decide"]
    lines += ["end "+name,"end Erdos132.CensusHistogram","#print axioms Erdos132.CensusHistogram."+name+".literal_counts"]
    write(name,lines)

def aggregation(name, definition, original, members, bins, use_map=False):
    lines=["import "+original]+["import "+x for x in members]+[
        "namespace Erdos132.CensusHistogram","namespace "+name,"open Erdos132.WordFrequency",
        "set_option maxRecDepth 60000","set_option maxHeartbeats 12000000"]
    words = "(census.map List.flatten).flatten" if use_map else original+".blocks.flatten"
    for r,num in enumerate(bins,3):
        simps = [definition,"List.flatten_cons","List.flatten_nil","hits_append","hits_nil"]
        if use_map: simps+=["List.map_cons","List.map_nil"]
        simps += [m+".r"+str(r) for m in members]
        lines += [f"theorem r{r} : hits {r} {words}={num} := by",
                  "  simp only ["+",".join(simps)+"] <;> decide"]
    lines += ["end "+name,"end Erdos132.CensusHistogram"]
    return lines+["#print axioms Erdos132.CensusHistogram."+name+".r"+str(r) for r in range(3,8)]

bands=[]
for start in range(0,len(block_names),16):
    index=start//16
    name=f"ExactHistogramBand{index:02d}"
    original=f"WordFrequencyBand{index:02d}"
    members=block_names[start:start+16]
    bins=[sum(x[i] for x in block_counts[start:start+16]) for i in range(5)]
    write(name,aggregation(name,original+".blocks",original,members,bins))
    bands.append(name)
write("ExactHistogramCensus",aggregation("ExactHistogramCensus","census","WordFrequencyCensus",bands,histogram,True))
grade(block_names[0])
independent(block_names[1:])
independent(bands)
grade("ExactHistogramCensus")
files=sorted(q for q in stage.iterdir() if q.suffix in {".lean",".olean",".log"})
(stage/"SHA256SUMS").write_bytes("".join(digest(q)+"  "+q.name+"\n" for q in files).encode("ascii"))
print("10,099 individual canonical eight-colour counts, 316 block proofs, 20 bands. Histogram",histogram)
