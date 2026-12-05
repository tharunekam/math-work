"""Generate and check site/colour bijections against the accepted 10,099 literal Lean candidates."""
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


def packed(permutation, bits):
    if sorted(permutation) != list(range(len(permutation))):
        raise ValueError("table does not give a permutation")
    reverse = [0] * len(permutation)
    for i, j in enumerate(permutation):
        reverse[j] = i
    def encode(p):
        return sum(x << (bits * i) for i, x in enumerate(p))
    return encode(permutation), encode(reverse)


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


def elim(sequence, member, definition):
    return [f"  simp only [{definition}, List.mem_cons, List.not_mem_nil, or_false] at {member}",
            "  rcases " + member + " with " + "|".join("rfl" for _ in sequence)]


subprocess.run(["lean", "--version"], check=True)
for line in (corpus / "SHA256SUMS").read_text(encoding="ascii").splitlines():
    sha, filename = line.split("  ", 1)
    path = corpus / filename
    if path.parent != corpus or digest(path) != sha:
        raise ValueError("census artifact content mismatch: " + filename)

reps = read_table(tables / "representatives.tsv")
assert [int(row["orbit"]) for row in reps] == list(range(325))
rows = sum((read_table(tables / f"maps-{i}.tsv") for i in range(5)), [])
assert [int(row["word_index"]) for row in rows] == list(range(10099))
block_names = []
for offset in range(0, len(rows), 32):
    block = rows[offset:offset + 32]
    number = offset // 32
    original = f"WordFrequency{number:03d}"
    name = f"OrbitCoverage{number:03d}"
    block_names.append(name)
    lines = ["import " + original, "import ThirteenOrbitRepresentatives",
             "namespace Erdos132.ThirteenWordOrbit", "namespace " + name,
             "open Erdos132.WordFrequency", "set_option maxRecDepth 20000",
             "set_option maxHeartbeats 8000000"]
    for j, row in enumerate(block):
        orbit = int(row["orbit"])
        assert 0 <= orbit < 325
        sites = [int(x, 16) for x in row["from_representative_sites"]]
        colours = [int(x, 8) for x in row["from_representative_colours"]]
        assert len(sites) == 13 and len(colours) in (6, 7)
        sf, sb = packed(sites, 4)
        cf, cb = packed(colours + list(range(len(colours), 8)), 3)
        lines += [f"private theorem word{j} : Covered {original}.word{j} := by",
                  f"  refine ⟨{orbit}, ⟨{sf},{sb},{cf},{cb}⟩, ?_⟩",
                  f"  rw [lookup{orbit}] <;> decide"]
    lines += [f"theorem covered {{w : Nat}} (mem : w ∈ {original}.words) : Covered w := by"]
    lines += elim(block, "mem", original + ".words")
    lines += [f"  · exact word{j}" for j in range(len(block))]
    lines += ["end " + name, "end Erdos132.ThirteenWordOrbit",
              "#print axioms Erdos132.ThirteenWordOrbit." + name + ".covered"]
    write(name, lines)

band_names = []
for start in range(0, len(block_names), 16):
    members = block_names[start:start + 16]
    original = f"WordFrequencyBand{start//16:02d}"
    name = f"OrbitCoverageBand{start//16:02d}"
    band_names.append(name)
    lines = ["import " + original] + ["import " + x for x in members] + [
        "namespace Erdos132.ThirteenWordOrbit", "namespace " + name, "open Erdos132.WordFrequency",
        f"theorem covered {{w : Nat}} (mem : ∃ piece ∈ {original}.blocks, w ∈ piece) : Covered w := by",
        "  obtain ⟨piece, listed, here⟩ := mem"]
    lines += elim(members, "listed", original + ".blocks")
    lines += ["  · exact " + x + ".covered here" for x in members]
    lines += ["end " + name, "end Erdos132.ThirteenWordOrbit",
              "#print axioms Erdos132.ThirteenWordOrbit." + name + ".covered"]
    write(name, lines)

assert len(block_names) == 316 and len(band_names) == 20
lines = ["import WordFrequencyCensus"] + ["import " + x for x in band_names] + [
    "namespace Erdos132.ThirteenWordOrbit", "open Erdos132.WordFrequency",
    "set_option maxRecDepth 20000",
    "theorem complete {w : Nat} (mem : ∃ group ∈ census, ∃ piece ∈ group, w ∈ piece) : Covered w := by",
    "  obtain ⟨group, listed, here⟩ := mem"]
lines += elim(band_names, "listed", "census")
lines += ["  · exact " + x + ".covered here" for x in band_names]
lines += ["end Erdos132.ThirteenWordOrbit", "#print axioms Erdos132.ThirteenWordOrbit.complete"]
write("ThirteenOrbitCoverage", lines)
for name in ("ThirteenWordOrbitCore", "ThirteenOrbitRepresentatives"):
    shutil.copyfile(source / "finite" / (name + ".lean"), stage / (name + ".lean"))
    grade(name)
# Test a full block on the kernel before using multiple independent processes.
grade(block_names[0])
independent(block_names[1:])
independent(band_names)
grade("ThirteenOrbitCoverage")

files = sorted(p for p in stage.iterdir() if p.suffix in {".lean", ".olean", ".log"})
(stage / "SHA256SUMS").write_bytes("".join(digest(p) + "  " + p.name + "\n" for p in files).encode("ascii"))
print("Kernel checked all 10,099 permutations into 325 named roots, testing 787,722 unordered edges.")
