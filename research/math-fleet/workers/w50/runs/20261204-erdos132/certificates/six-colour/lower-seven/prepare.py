"""Read the pinned primary graph tables and preserve all signed seven-site row IDs."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

src, release, dest = map(Path, sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
def write(name,rows):
    (dest/name).write_text("".join("".join(map(str,row))+"\n" for row in rows))
for n,count in [(6,20229),(7,4667)]:
    v=json.loads((src/f"L{n}.json").read_bytes())
    assert v["n"]==n and len(v["patterns"])==v["count"]==count
    write(f"L{n}.tsv",v["patterns"])
assert hashlib.sha256(release.read_bytes()).hexdigest()=="c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3"
with gzip.open(release,"rt") as stream:
    negative=[json.loads(l) for l in stream]
assert len(negative)==10065 and all(r["n"]==7 for r in negative)
write("negative7.tsv",[r["pattern"] for r in negative])
