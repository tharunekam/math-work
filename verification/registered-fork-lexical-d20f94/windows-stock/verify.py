"""Authenticate both complete stock-checker archives of the same A239207 source."""
import hashlib
import json
from pathlib import Path
import re
import zipfile

HERE = Path(__file__).resolve().parent
RECEIPT = json.loads((HERE / "windows-stock.json").read_bytes())
SOURCE = "792d709364805aa02adcdcd6ac43d7e6c19c312621d31a4c97e3f473ee4a5f26"
BLOB = "5e7667285ae96ef25d6bad70c95c8533433b0859"
TARGET = "OMA.R_oeis_a239207_R1.H1"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
KNOWN_ARCHIVES = {
    48206715410: "1cc3564482f4dfac6f23184a4a24ddce01abc1581921b058dbb65fda792cc0bd",
    48207240645: "41d6cd841535ab4493917e27f6db4ed7d44255f88721eb085401869f9322e696",
}


def git_id(kind, data):
    return hashlib.sha1(f"{kind} {len(data)}\0".encode() + data).hexdigest()


def verify_run(run):
    path = HERE / run["archive_file"]
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    assert digest == run["archive_sha256"] == KNOWN_ARCHIVES[run["run"]]
    assert path.stat().st_size == run["archive_bytes"]
    with zipfile.ZipFile(path) as archive:
        assert archive.testzip() is None
        assert len(archive.infolist()) == len(set(archive.namelist())) == run["member_count"]
        source = archive.read("source.lean")
        assert len(source) == 502670
        assert hashlib.sha256(source).hexdigest() == SOURCE
        assert git_id("blob", source) == run["source_git_blob"] == BLOB
        commit = archive.read("fork-commit.txt")
        assert git_id("commit", commit) == run["candidate"]
        assert ("parent " + run["base"]).encode() in commit.splitlines()
        assert archive.read("tree-delta.txt").decode().strip() == "A\t" + run["lean_source"]
        inputs = json.loads(archive.read("checked-inputs.json"))
        assert inputs[run["lean_source"]]["git_blob"] == BLOB
        assert int(archive.read("stock-exit-code.txt")) == 0
        raw = archive.read("verdict.json")
        assert hashlib.sha256(raw).hexdigest() == run["verdict_sha256"]
        verdict = json.loads(raw)
        assert verdict["ok"] and verdict["verdict"] == "accepted" and verdict["errors"] == []
        assert verdict["file"] == run["lean_source"]
        assert verdict["target"] == TARGET and verdict["theorem"] == "OMA.solution"
        assert json.loads(archive.read("axiom-audit.json"))["axioms"] == AXIOMS
        assert "'OMA.solution' depends on axioms: [" + ", ".join(AXIOMS) + "]" in verdict["log"]
        parents = {}
        for line in archive.read("prerequisite-objects.sha256").decode().splitlines():
            sha256, name = line.split()
            parents[name.lstrip("*")] = sha256
        assert parents == run["prerequisite_objects"]
        nonce = re.search(r"OMA_AUDIT_[0-9a-f]{32}", verdict["log"])
        assert nonce
        print(run["run"], run["candidate"], verdict["verdict"], nonce.group())
        return parents, nonce.group()


runs = RECEIPT["original_source_runs"]
assert {run["run"] for run in runs} == set(KNOWN_ARCHIVES) and len(runs) == 2
first, second = map(verify_run, runs)
assert first[0] == second[0] and first[1] != second[1]
