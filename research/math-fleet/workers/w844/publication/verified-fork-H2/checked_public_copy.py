"""Bind all private staging inputs to the exact checked-out public fork revision."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import subprocess


def git(directory, *arguments):
    return subprocess.check_output(["git", "-C", str(directory), *arguments], text=True).strip()


workspace = Path(os.environ["GITHUB_WORKSPACE"])
fork = workspace / "fork"
work = workspace / "work"
directory = work / "research/math-fleet/workers/w844"
source = directory / "bounded/check.py"
spec = importlib.util.spec_from_file_location("w844_bounded", source)
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
expected_head = os.environ["PUBLIC_HEAD"]
assert git(fork, "rev-parse", "HEAD") == expected_head
assert git(fork, "rev-parse", "HEAD^{tree}") == "dadcf76a1576fb50623ddbb782ab354cb6bc03d9"
assert checker.ENDPOINT == 4 and checker.PART == 2 and checker.SUBDIVISION is None
rows = checker.selected_sources(workspace)
assert len(rows) == 4 and rows[-1][2] == os.environ["PROOF"]
assert checker.EXPECTED_BLOBS[rows[-1][2]] == "52a995c12676b8720962df01a3b0f78fb148f41e"
receipt = {}
for repository, folder, relative in rows:
    public_file = fork / relative
    staging_file = repository / checker.SOURCE_ROOT / folder / relative
    actual = public_file.read_bytes()
    expected = checker.EXPECTED_BLOBS[relative]
    git_blob = hashlib.sha1(b"blob " + str(len(actual)).encode() + b"\0" + actual).hexdigest()
    assert git_blob == expected == git(fork, "rev-parse", "HEAD:" + relative)
    assert actual == staging_file.read_bytes()
    staging_file.write_bytes(actual)
    receipt[relative] = {"git_blob": git_blob, "sha256": hashlib.sha256(actual).hexdigest(),
                         "bytes": len(actual)}
catalog = json.loads((workspace / "canonical/data/catalog.json").read_text())
assert catalog["meta"]["upstreamCommit"] == os.environ["FCPIN"]
out = workspace / "results"
out.mkdir(exist_ok=True)
(out / "verified-public-fork.json").write_text(json.dumps({
    "repository": "tharunekam/open-math-agents", "head": expected_head,
    "base": os.environ["BASE"], "tree": git(fork,"rev-parse","HEAD^{tree}"),
    "formal_conjectures": os.environ["FCPIN"], "files": receipt,
}, indent=2) + "\n")
