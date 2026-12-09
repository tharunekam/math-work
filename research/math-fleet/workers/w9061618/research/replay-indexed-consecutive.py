"""Replay the indexed fifth and sixth census layers with exact table continuity."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import gzip
import json
import os
import re
import shlex
import shutil
import subprocess
import sys

parser = ArgumentParser(description=__doc__)
parser.add_argument("kernel", type=Path)
parser.add_argument("source", type=Path)
parser.add_argument("evidence", type=Path)
parser.add_argument("rank", type=int, choices=[5, 6])
parser.add_argument("--source-commit", required=True)
args = parser.parse_args()
kernel = args.kernel.resolve()
source = args.source.resolve()
evidence = args.evidence.resolve()
baseline = evidence / "baseline"
stage = evidence / "indexed"
tables = evidence / "original"
rank = args.rank
if not re.fullmatch("[a-f0-9]{40}", args.source_commit):
    parser.error("expected a full source revision")
version = subprocess.check_output([str(kernel), "--version"], text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
evidence.mkdir(parents=True, exist_ok=True)
evidence.joinpath("commit.txt").write_text(args.source_commit + "\n")
evidence.joinpath("lean-version.txt").write_text(version)
stage.mkdir(exist_ok=True)


def script(name, *arguments):
    subprocess.run([sys.executable, str(source / name), *map(str, arguments)], check=True)


def checked_module(name, source_file, declarations):
    src = stage / (name + ".lean")
    shutil.copyfile(source_file, src)
    args = [str(kernel), "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
            "-o", name + ".olean", name + ".lean"]
    search = "." + os.pathsep + str(baseline)
    (stage / (name + ".command")).write_text("LEAN_PATH=" + shlex.quote(search) + " " + shlex.join(args) + "\n")
    with (stage / (name + ".stdout")).open("wb") as stdout, (stage / (name + ".stderr")).open("wb") as stderr:
        result = subprocess.run(args, cwd=stage, env={**os.environ, "LEAN_PATH": search},
                                stdout=stdout, stderr=stderr)
    (stage / (name + ".exit")).write_text(str(result.returncode) + "\n")
    output = (stage / (name + ".stdout")).read_text()
    errors = (stage / (name + ".stderr")).read_text()
    if result.returncode or errors:
        raise RuntimeError((name, result.returncode, output[-2400:], errors[-2400:]))
    messages = [json.loads(line) for line in output.splitlines()]
    assert len(messages) == len(declarations), (name, messages)
    for declaration, message in zip(declarations, messages, strict=True):
        data = message["data"]
        assert message["severity"] == "information" and "'" + declaration + "'" in data, data
        axioms = re.search(r"depends on axioms: \[([^\]]*)\]", data)
        assert "does not depend on any axioms" in data or (
            axioms and set(axioms[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}
        ), data
        print(data, flush=True)


if rank == 5:
    script("replay-census-closure.py", kernel, source, baseline, "--depth", 4,
           "--source-commit", args.source_commit)
    script("make-census-edges.py", source / "w632-original-enumerate.mjs", tables, 6, "--edges-only")
    for depth in range(1, 5):
        name = f"rank-{depth}.json"
        assert (tables / name).read_bytes() == (baseline / name).read_bytes(), name
    checked_module("E19IndexedCensus", source / "E19IndexedCensus.lean", [
        "E19IndexedCensus." + suffix for suffix in [
            "Bank.address_mem", "valid_of_address", "checked_of_addresses", "leaf_entry",
            "branch_entries", "extend_family"
        ]
    ])
else:
    assert (baseline / "commit.txt").read_text().strip() == args.source_commit
    assert (stage / "E19CensusFirst5.exit").read_text().strip() == "0"

json_file = tables / f"rank-{rank}.json"
original = json_file.read_bytes()
committed = gzip.decompress((source / "census-indexed" / f"rank-{rank}-witnesses.json.gz").read_bytes())
assert original == committed, "regenerated original table differs from the committed witness"
table = json.loads(original)
old = [p for p, _ in table["parents"]]
previous = json.loads((tables / f"rank-{rank - 1}.json").read_bytes())["models"]
assert old == previous, "predecessor order mismatch"
counts = (len(old), len(table["models"]), sum(len(es) for _, es in table["parents"]))
assert counts == {5: (223, 1034, 2466), 6: (1034, 4823, 12568)}[rank], counts
print("Original table", rank, counts, sha256(original).hexdigest(), flush=True)
existing_bank = {p.name: p.read_bytes() for p in stage.glob(f"E19IndexedRank{rank - 1}Bank*.lean")}
script("make-indexed-layer.py", json_file, stage, rank, "--chunk", 8, "--definitions-per-module", 4)
if rank == 6:
    emitted = {p.name: p.read_bytes() for p in stage.glob("E19IndexedRank5Bank*.lean")}
    assert existing_bank and emitted == existing_bank, "rank six changed the proved rank-five bank"
script("check-indexed-layer.py", kernel, stage, baseline, rank, "--join", "--resume", "--memory-retries", 2)
if rank == 5:
    checked_module("E19CensusFirst5", source / "indexed-adapters" / "E19CensusFirst5.lean",
                   ["E19CensusFirst5.covers"])
print(f"Checked indexed rank {rank}: {counts[0]} parents, {counts[1]} models, {counts[2]} edges", flush=True)
