from pathlib import Path
from hashlib import sha256
import json,sys
m=json.loads(Path(__file__).with_name("repair.json").read_text())
raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()==m["original_sha256"]
s=raw.decode("utf-8")
for e in m["edits"]:
    assert s.count(e["before"])==e["count"]
    s=s.replace(e["before"],e["after"])
marker="namespace W402.LongestPath.Fixed.P13"
assert s[s.index(marker):]==raw.decode("utf-8")[raw.decode("utf-8").index(marker):]
out=s.encode("utf-8")
assert len(out)==m["source_bytes"] and sha256(out).hexdigest()==m["source_sha256"]
Path(sys.argv[2]).write_bytes(out)
print("Exact repair reproduced; Lean not run")
