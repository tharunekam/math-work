"""Compose the complete sparse physical catalogue with exact opposite-half exclusions."""
from hashlib import sha1, sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
REPO = "tharunekam/math-work"
BASE = "afaa22550b97ac63032f2a10f5b96afc83771980"
CENSUS = "922c7e82745ff2a7959c7a40b758ab6438bed3fd"
PRIOR = "ea256c557a19175ef7970286c71faa34f7479641"
COMPILER = "Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
NS = "Erdos142Interval90.SparseOuter21"
PINNED = {
    "census/DenseRightSpectrum.lean": "fe281afc392eecd91f3358ac392265cf8fda46ab",
    "census/Fibre21.lean": "ef2a99073b41751b3da793c700ce05a6209ec8fb",
    "boundary/matrix/sparse-central-tails.json": "ef00a44785f13d82f99ae5d2a71bdc4b1f60aed8",
    "boundary/SparseCentral.lean": "64d344ea0a92a826a7f033fb47794d669333b224",
}
build, producer, prior, exe, output = [Path(arg).resolve() for arg in sys.argv[1:]]
build.mkdir(parents=True, exist_ok=True)
output.mkdir(parents=True, exist_ok=True)
assert not any(build.iterdir())
assert os.environ["GITHUB_REPOSITORY"] == REPO
assert os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w382"

def digest(raw):
    return sha256(raw).hexdigest()

def git_head(path):
    return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()

assert git_head(producer) == BASE and git_head(prior) == PRIOR
for filename, expected in PINNED.items():
    data = (producer / filename).read_bytes()
    assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == expected

sys.path.insert(0, str(producer / "census"))
from fibre_archives import restore
from native_project import configure

stock, version, _ = configure(build, prior, exe)
assert version == COMPILER
archives = []
def archive(run_id, job_id, head, artifact_id, size, checksum):
    endpoint = f"repos/{REPO}/actions/"
    def gh(path):
        return subprocess.check_output(["gh", "api", endpoint + path])
    job = json.loads(gh(f"jobs/{job_id}"))
    assert job["run_id"] == run_id and job["head_sha"] == head and job["conclusion"] == "success"
    meta = json.loads(gh(f"artifacts/{artifact_id}"))
    assert (meta["workflow_run"]["id"], meta["workflow_run"]["head_sha"]) == (run_id, head)
    assert meta["digest"] == "sha256:" + checksum and meta["size_in_bytes"] == size and not meta["expired"]
    raw = gh(f"artifacts/{artifact_id}/zip")
    assert len(raw) == size and digest(raw) == checksum
    package = ZipFile(BytesIO(raw))
    assert len(package.namelist()) == len(set(package.namelist())) and package.testzip() is None
    archives.append({"run": run_id, "job": job_id, "source": head, "artifact": artifact_id,
                     "bytes": size, "sha256": checksum})
    return package

with archive(47705347330, 146258520286, BASE, 16016791668, 22764287,
             "3cebfd2e8454d2654fad02a8bb0d9a406061bbbea63857550ce8eae67d6d87cb") as original:
    inner = original.read("fibre21-base.zip")
    assert digest(inner) == "8ade34de1f250d30f19eca176109e38d00601dd7082f8670b59f38d3d5af7877"
    packed = build.parent / "fibre21-base.zip"
    packed.write_bytes(inner)
    base_receipt = restore(packed, build, {"worker": BASE, "run": "47705347330",
                           "compiler": COMPILER, "kind": "base", "exit_status": 0})
    assert base_receipt["pilot"]["declaration"] == "checked0131to0132"
    assert "Erdos142Interval90.Fibre21.Checked.back_valid" in base_receipt["axioms"]
    packed.unlink()

sources = {}
with archive(47702718617, 146250201765, CENSUS, 16016215941, 3221046,
             "e428b33f794efbdbf201233e5e6a30fb104660b00b64ce12acc718392f642b1a") as original:
    census_receipt = json.loads(original.read("sparse-central-catalogue.json"))
    assert census_receipt["source"] == CENSUS and census_receipt["compiler"] == COMPILER
    assert census_receipt["exit_status"] == 0 and census_receipt["physical_words"] == 1303
    assertions = census_receipt["axioms"]
    assert set(assertions) == {"Erdos142Interval90.SparseCentral.Original." + name
                               for name in ("all_halves", "all_right", "catalogue_size")}
    assert all(set(values) <= stock.ALLOWED for values in assertions.values())
    for name in original.namelist():
        if not name.startswith("Sparse") or not name.endswith((".lean", ".olean")):
            continue
        assert PurePosixPath(name).name == name, name
        raw = original.read(name)
        target = build / name
        if target.exists():
            assert target.read_bytes() == raw, name
        else:
            target.write_bytes(raw)
        sources[name] = digest(raw)
    assert {"SparseCentralCatalogue.lean", "SparseCentralCatalogue.olean"} <= sources.keys()
    assert all(name[:-6] + ".lean" in sources for name in sources if name.endswith(".olean"))

commands = []
def process(working, log, *arguments):
    command = [str(exe), "-DwarningAsError=true", "-M4096", *arguments]
    started = time.monotonic()
    with log.open("wb") as stream:
        result = subprocess.run(command, cwd=working, env=dict(os.environ, LEAN_PATH=str(working)),
                                stdout=stream, stderr=subprocess.STDOUT, timeout=2700)
    stdout = log.read_text(encoding="utf-8")
    record = {"command": command, "source_sha256": digest((working / arguments[-1]).read_bytes()),
              "exit_status": result.returncode, "stdout": stdout, "seconds": time.monotonic() - started}
    if "-o" in arguments and result.returncode == 0:
        obj = working / arguments[arguments.index("-o") + 1]
        assert obj.stat().st_size > 64
        record["object_sha256"] = digest(obj.read_bytes())
    commands.append(record)
    (output / (log.stem + ".execution.json")).write_text(json.dumps(record) + "\n", encoding="utf-8")
    if result.returncode or re.search(r"(?m)\b(?:error|warning):", stdout):
        raise RuntimeError(str(log) + "\n" + stdout[-6000:])
    print(log.stem, round(record["seconds"], 2), flush=True)

stock.checked_process = process
folders = [producer / part for part in ("boundary", "near45", "census", "lean", "extrema",
                                         "affine", "unit", "joins", "halves", "forest")]
seen = set()
def ensure(module):
    if module == "Std" or module in seen:
        return
    seen.add(module)
    source = build / (module + ".lean")
    if not source.exists():
        if module in stock.BASE:
            source.write_bytes(stock.pinned_input(module, prior)[1])
        else:
            origin = next(folder / source.name for folder in folders if (folder / source.name).is_file())
            shutil.copyfile(origin, source)
    for dependency in stock.imports(source):
        ensure(dependency)
    if not source.with_suffix(".olean").exists():
        stock.kernel(build, module)

for module in ("SparseCentralCatalogue", "DenseRightSpectrum", "Fibre21Scores"):
    ensure(module)
assert (build / "SparseCentral.lean").read_bytes() == (producer / "boundary/SparseCentral.lean").read_bytes()
assert (build / "DenseRightSpectrum.lean").read_bytes() == (producer / "census/DenseRightSpectrum.lean").read_bytes()
shutil.copyfile(HERE / "SparseOuter21.lean", build / "SparseOuter21.lean")
stock.kernel(build, "SparseOuter21")

rows = json.loads((producer / "boundary/matrix/sparse-central-tails.json").read_bytes())
words = [w for k in (18, 19) for row in rows if row["k"] == k for w in row["words"]]
assert len(words) == len(set(words)) == 1303
assert all(w < 2**45 and w.bit_count() == 21 and (w % 4096).bit_count() <= 3 for w in words)
def balanced(items, join):
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return join(balanced(items[:mid], join), balanced(items[mid:], join))

def emit(name, imports, body):
    lines = ["import " + mod for mod in imports] + ["", "namespace " + NS,
             "open FourTermInterval FourTermInterval.Extrema",
             "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
    (build / (name + ".lean")).write_text("\n".join(lines + body + ["end " + NS, ""]),
                                          encoding="utf-8", newline="\n")
    stock.kernel(build, name)

def glue(ids, number, body):
    ws = balanced(["words" + i for i in ids], lambda a,b: f"({a} ++ {b})")
    fact = balanced(["done" + i for i in ids], lambda a,b: f"(append {a} {b})")
    body += [f"def words{number} : List Nat := {ws}", f"theorem done{number} : Checked words{number} := {fact}"]

chunks = [words[i:i+4] for i in range(0, len(words), 4)]
pages = []
page_ids = []
for start in range(0, len(chunks), 8):
    body = []
    ids = []
    for i in range(start, min(start + 8, len(chunks))):
        tag = f"C{i:03}"
        ids.append(tag)
        body += [f"private def words{tag} : List Nat := {chunks[i]}",
                 f"private theorem done{tag} : Checked words{tag} := of_all (by decide +kernel)"]
    tag = f"P{start//8:03}"
    glue(ids, tag, body)
    module = "SparseOuter21" + tag
    emit(module, ["SparseOuter21"], body)
    pages.append(module)
    page_ids.append(tag)

body = []
glue(page_ids, "All", body)
body += [
    "private theorem agrees : SparseCentral.Original.originalWords = wordsAll := by decide +kernel",
    "theorem right_upper {s : Nat → Bool} (free : Free s 90)",
    "    (left : count s 0 45 = 21) (few : count s 0 12 ≤ 3) : count s 45 45 ≤ 17 := by",
    "  have all : Checked SparseCentral.Original.originalWords := by",
    "    rw [agrees]",
    "    exact doneAll",
    "  exact right_of_catalogue all free left few",
    "theorem upper38 {s : Nat → Bool} (free : Free s 90)",
    "    (left : count s 0 45 = 21) (few : count s 0 12 ≤ 3) : count s 0 90 ≤ 38 := by",
    "  have pieces : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45",
    "  have tail := right_upper free left few",
    "  omega",
]
emit("SparseOuter21Complete", pages, body)
declarations = [("SparseOuter21Complete", NS + "." + n) for n in ("right_upper", "upper38", "attained")]
axioms = stock.audit(build, "AuditSparseOuter21", declarations)
record = {"source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"], "compiler": version,
          "original_archives": archives, "original_sparse_objects": sources, "input_blobs": PINNED,
          "words": len(words), "pages": len(pages), "chunks": len(chunks), "threshold": 18,
          "sharp_whole_bound": 38, "attaining_board": "286654987325894456583614478",
          "commands": commands, "axioms": axioms, "exit_status": 0}
(output / "verified.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
print(json.dumps({k:record[k] for k in ("source","words","pages","threshold","sharp_whole_bound","axioms","exit_status")}))
