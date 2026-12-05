"""Reconstitute the byte-exact archived resolution graph from its pinned Git objects."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1,sha256
import json
from pathlib import Path
import subprocess
import sys

commit="a9da99328ebb8b1175cf3c81080e913c11dc0925"
folder="research/math-fleet/workers/w382/search/catalogue-resolution/"
repo,destination=sys.argv[1],Path(sys.argv[2])
def git(*args):
    return subprocess.check_output(["git","-C",repo,*args])
manifest=json.loads(git("show",commit+":"+folder+"manifest.json"))
def read(item):
    blob=git("show",commit+":"+folder+item["name"])
    assert len(blob)==item["size"] and sha1(b"blob "+str(len(blob)).encode()+b"\0"+blob).hexdigest()==item["sha"]
    return blob
# Each blob is audited before its bytes are included in the proof stream.
with ThreadPoolExecutor(max_workers=3) as pool:
    archive=b"".join(pool.map(read,manifest["parts"]))
h=sha256(archive).hexdigest()
assert len(archive)==manifest["size"] and h==manifest["sha256"]=="fd950209e59dd7661007161f8448a56d807b6fa8564a2523afbe1766708a2e67"
destination.write_bytes(archive)
print(h,len(archive),flush=True)
