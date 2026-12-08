"""Verify the named fork checkout against the stock-accepted force127 submission."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def verify_checkout(checker, binding, original):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=checker)

    def ref(revision):
        return git("rev-parse", revision).decode().strip()

    candidate = binding["candidate"]
    base = binding["base"]
    name = binding["proof_path"]
    assert ref("HEAD") == candidate and ref("HEAD^") == base
    assert ref("HEAD^{tree}") == binding["tree"]
    assert git("rev-list", "--parents", "-n1", "HEAD").decode().split() == [candidate, base]
    assert git("diff", "--no-renames", "--name-status", base, candidate).decode().splitlines() == ["A\t" + name]
    assert not git("status", "--porcelain").strip()
    origin = git("remote", "get-url", "origin").decode().strip().removesuffix(".git")
    assert origin in ["https://github.com/" + binding["repository"], "git@github.com:" + binding["repository"]]

    source = (checker / name).read_bytes()
    assert git("show", candidate + ":" + name) == source
    assert hashlib.sha256(original).hexdigest() == binding["accepted_source_sha256"]
    lines = original.splitlines(keepends=True)
    assert [i for i, line in enumerate(lines) if line.startswith(b"/-!")] == [2, 7193]
    assert lines[7193].startswith(b"/-! The support witness,")
    lines[7193] = lines[7193].replace(b"/-!", b"/-", 1)
    assert b"".join(lines) == source
    assert hashlib.sha256(source).hexdigest() == binding["sha256"]
    assert ref(candidate + ":" + name) == binding["proof_blob"]
    assert json.loads((checker / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == binding["formal"]
    for path, blob in (binding["checker_blobs"] | binding["ancestors"]).items():
        assert ref(base + ":" + path) == ref(candidate + ":" + path) == blob
        assert git("hash-object", "--", path).decode().strip() == blob

    required = subprocess.check_output(
        [sys.executable, "-I", "tools/proof_checkout.py", "--prerequisites", name], cwd=checker, text=True
    ).splitlines()
    found = {path for path in required if git("ls-tree", base, "--", path).strip()}
    assert found == set(binding["ancestors"]), found
    lint = subprocess.check_output(
        [sys.executable, "-I", "tools/lint.py", name, "data/catalog.json"], cwd=checker
    )
    result = json.loads(lint)
    assert result["ok"] and not result["errors"] and result["theorem"] == "OMA.solution"
    assert result["target"] == binding["target"] and result["prerequisite"] in found
    return source, lint


def main():
    work = Path.cwd()
    research = work / "research"
    checker = work / "checker"
    packet = work / os.environ["PACKET"]
    results = work / "results"
    binding_path = Path(__file__).with_name("source-bindings.json")
    binding = json.loads(binding_path.read_bytes())
    original = (research / binding["evidence_path"]).read_bytes()
    source, lint = verify_checkout(checker, binding, original)
    results.mkdir(exist_ok=True)
    (results / "initial-lint.json").write_bytes(lint)
    shutil.copyfile(binding_path, results / "source-bindings.json")
    target = packet / binding["proof_path"]
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(source)
    request = {
        "base": binding["candidate"],
        "canonical": binding["base"],
        "formal": binding["formal"],
        "proofs": {target.name: binding["sha256"]},
        "session": "sess-20261208-1407-e5e9",
    }
    (packet / "request.json").write_text(json.dumps(request, indent=2) + "\n", encoding="utf-8")
    recorder = work / "recorder/research/math-fleet/workers/w852/publication/registered83-5382/check_clean.py"
    shutil.copyfile(recorder, packet / "check_batch.py")
    print("Verified named force127 fork commit", binding["candidate"], "with", len(binding["ancestors"]), "canonical ancestors.")


if __name__ == "__main__":
    main()

