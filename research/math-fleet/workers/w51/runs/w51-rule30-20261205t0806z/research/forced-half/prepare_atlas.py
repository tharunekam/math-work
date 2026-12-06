"""Materialize the immutable 4,096-seed atlas for the existing scoped Lean checker."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys

root = Path.cwd()
commit = os.environ["GITHUB_SHA"]
seven = Path(sys.argv[1])
source = seven / "r2-atlas"
out = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)

def git(*args):
    return subprocess.check_output(["git", *args])

assert git("rev-parse", "HEAD").decode().strip() == commit
groups = ["W51ForcedCoverGroup%02d" % n for n in range(16)]
names = ["W51ForcedCoverRange", *groups, "W51ForcedCoverCatalogue"]
assert sorted(p.stem for p in source.glob("*.lean")) == sorted(names)
covered = []
objects = {}
for name in names:
    path = source / (name + ".lean")
    target = seven / path.name
    assert not target.exists()
    raw = path.read_bytes()
    relative = path.resolve().relative_to(root.resolve()).as_posix()
    expected = git("rev-parse", commit + ":" + relative).decode().strip()
    assert raw == git("show", commit + ":" + relative)
    assert sha1(b"blob " + str(len(raw)).encode() + b"\x00" + raw).hexdigest() == expected
    assert not re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b", raw)
    if name in groups:
        found = re.findall(rb"private theorem part(\d+) : Window (\d+) 16 := by\n  unfold Window\n  decide \+kernel", raw)
        assert [int(index) for index, _ in found] == list(range(16))
        starts = [int(start) for _, start in found]
        assert starts == list(range(groups.index(name)*256, (groups.index(name)+1)*256, 16))
        for start in starts:
            covered.extend(range(start, start+16))
    target.write_bytes(raw)
    objects[name] = dict(source=relative, blob=expected, bytes=len(raw), sha256=sha256(raw).hexdigest())
assert covered == list(range(4096))
record = dict(source=commit, modules=objects, seeds=len(covered), leaf_proofs=256,
              groups=16, starts=[0,31], strides=[2,32], witness_before=450, root_proved=False)
(out / "finite-atlas-sources.json").write_text(json.dumps(record, indent=2) + "\n")
print("The 18 tracked Lean files match their immutable Git blobs; all 4096 seeds occur exactly once.")
