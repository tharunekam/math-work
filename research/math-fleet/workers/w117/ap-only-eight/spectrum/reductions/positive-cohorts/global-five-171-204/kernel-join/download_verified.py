"""Authenticate all eight immutable ordinary-kernel outputs, then unpack their checked sources."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

packet, target = (Path(p).resolve() for p in sys.argv[1:])
rows = json.loads((packet / "kernel-artifacts.json").read_text())["lanes"]
assert [r["lane"] for r in rows] == list(range(8))
target.mkdir(parents=True, exist_ok=True)
for r in rows:
    data = target / f'lane-{r["lane"]}.zip'
    endpoint = f'/repos/tharunekam/math-work/actions/artifacts/{r["artifact_id"]}/zip'
    with data.open("wb") as out:
        subprocess.run(["gh", "api", endpoint], stdout=out, check=True)
    assert data.stat().st_size == r["bytes"]
    assert hashlib.sha256(data.read_bytes()).hexdigest() == r["sha256"]
    lane = target / str(r["lane"])
    with ZipFile(data) as archive:
        assert all(not p.startswith(("/", "\\")) and ".." not in Path(p).parts for p in archive.namelist())
        assert "complete.json" in archive.namelist()
        archive.extractall(lane)
    data.unlink()
