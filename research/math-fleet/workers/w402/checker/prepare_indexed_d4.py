"""Stage the exact registered parent and the independently reconstructed 3,267-row compact proof."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

worker,canonical,packet=(Path(p).resolve() for p in sys.argv[1:])
root=json.loads((worker/"publication/all-distances.json").read_bytes())["rows"][0]
candidate=json.loads((worker/"checker/compact-d4-index-banks.json").read_bytes())
rows=[(root["path"],root["sha256"],root["blob"],root["bytes"], (worker/root["source"]).read_bytes()),
      (candidate["path"],candidate["outputSource"],candidate["blob"],candidate["bytes"],(packet/"files"/candidate["path"]).read_bytes())]
if len(rows[1][-1])!=524145 or candidate["original_stock_job"]!=146100863554:
    raise ValueError("unexpected candidate provenance")
for path, digest, blob, expected, raw in rows:
    if (len(raw)!=expected or hashlib.sha256(raw).hexdigest()!=digest or
        hashlib.sha1(b"blob "+str(expected).encode()+b"\0"+raw).hexdigest()!=blob or (canonical/path).exists()):
        raise ValueError("invalid input "+path)
    for base in [canonical,packet/"files"]:
        target=base/path
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(raw)
for path,*_ in rows:
    p=subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",path,"data/catalog.json"],cwd=canonical,capture_output=True)
    (packet/(Path(path).stem+"-lint.json")).write_bytes(p.stdout)
    if p.returncode or json.loads(p.stdout).get("ok") is not True:
        raise ValueError("canonical linter rejected "+path+" "+p.stdout.decode(errors="replace")[-1500:])
(packet/"sha256.txt").write_text("".join(digest+"  "+path+"\n" for path,digest,*_ in rows))
(packet/"indexedd4.txt").write_text(candidate["path"]+"\n")
print("W402_INDEXED_D4",candidate["outputSource"],candidate["bytes"],flush=True)
