"""Replay the remaining minimum-link cases at the 25-cell cap and retain exact streams."""
import base64
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

binary, links, directory, first, last = sys.argv[1:]
root = Path(directory)
root.mkdir(exist_ok=True)
for n,line in enumerate(Path(links).read_text().splitlines()):
    if n < int(first) or n >= int(last): continue
    out=root/f"{n:03d}.json"
    if out.exists():
        old=json.loads(out.read_text())
        assert old["link"]==line and old["exit"]==0
        continue
    result=subprocess.run([binary,"25"],input=line+"\n",text=True,capture_output=True,check=True)
    raw=result.stderr.encode(); count=len(raw.splitlines())
    if result.stdout:
        assert result.stdout.strip().endswith("closed="+str(count))
    else:
        d,*L=map(int,line.split())
        assert max(L).bit_length()+1>100//d
        assert not raw
    payload={"case":n,"link":line,"stdout":result.stdout.strip(),"exit":0,"presentations":count,
             "sha256":hashlib.sha256(raw).hexdigest(),"gzip_base64":base64.b64encode(gzip.compress(raw,mtime=0)).decode()}
    text=json.dumps(payload,separators=(",",":"))
    tmp=out.with_suffix(".tmp");tmp.write_text(text);assert json.loads(tmp.read_text())==payload;tmp.replace(out)
    print(n,count,result.stdout.strip(),flush=True)
