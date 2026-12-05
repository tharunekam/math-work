"""Print the authentic Lean diagnostics for the pinned original interpretation run."""
from hashlib import sha256
from pathlib import Path
import json
import sys
import zipfile

original=Path(sys.argv[1])
assert sha256(original.read_bytes()).hexdigest()=="657d64b30ed0b51b8757e264849a39751bf92b7a8271cf5d3cf2af8eebcfdfb2"
with zipfile.ZipFile(original) as archive:
    assert archive.testzip() is None
    record=json.loads(archive.read("receipt.json"))
    assert record["source_commit"]=="5909a2a90bfbdc8e63d479f190723773fbcacaaa" and str(record["run"])=="47552810680"
    assert record["files"]["W51CoverageKernel"]["passed"] and record["files"]["W51CoverageTrial"]["passed"]
    assert not record["files"]["W51CoveragePhysical"]["passed"]
    source=archive.read("W51CoveragePhysical.source.lean")
    info=record["files"]["W51CoveragePhysical"]
    assert info["source_sha256"]==sha256(source).hexdigest()
    print(record["lean"])
    for message in info["diagnostics"]:
        print(json.dumps(message,ensure_ascii=False),flush=True)
    print(archive.read("W51CoveragePhysical.stderr").decode())
