"""Reproduce the exact H3 repair from its immutable source. No Lean acceptance claimed."""
from pathlib import Path
from hashlib import sha256
import json, re, sys
m=json.loads(Path(__file__).with_name("repair.json").read_text(encoding="utf-8"))
src=Path(sys.argv[1]).read_bytes()
assert sha256(src).hexdigest()==m["original_sha256"]
s=src.decode("utf-8")
for e in m["edits"]:
    assert s.count(e["before"])==e["count"], e
    s=s.replace(e["before"],e["after"])
parts=s.split("/-!")
assert len(parts)-2==m["documentation_comments_normalized"]
s=parts[0]+"/-!"+"/-".join(parts[1:])
out=s.encode("utf-8")
assert len(out)==m["source_bytes"]
assert sha256(out).hexdigest()==m["source_sha256"]
assert re.search(r"^theorem OMA\.solution\s*:.*$",s,re.M).group(0)==m["target"]
Path(sys.argv[2]).write_bytes(out)
print(json.dumps({"sha256":sha256(out).hexdigest(),"bytes":len(out),"status":"source transformation verified; Lean not run"}))
