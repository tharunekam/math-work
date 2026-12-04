"""Compile the complete raw-input bridge and its closed table-validity proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from assemble import generate

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lean',type=Path)
    ap.add_argument('directory',type=Path)
    ap.add_argument('receipt',type=Path)
    a=ap.parse_args()
    directory=a.directory.resolve()
    directory.mkdir(parents=True,exist_ok=True)
    src=generate('standalone').encode()
    file=directory/'ConditionalRaw.lean'
    file.write_bytes(src)
    lean=a.lean.resolve()
    cmd=[str(lean),'-j1','-DElab.async=false','-s','131072','-o','ConditionalRaw.olean',file.name]
    t=time.monotonic()
    r=subprocess.run(cmd,cwd=directory,capture_output=True,text=True)
    rec={'version':subprocess.check_output([str(lean),'--version'],text=True).strip(),
         'scope':'Full 14536-row certified input and exact pinned coloring statement, conditional on four raw refutation equalities.',
         'command':cmd, 'source_sha256':hashlib.sha256(src).hexdigest(),
         'exit_code':r.returncode,'seconds':round(time.monotonic()-t,3),'stdout':r.stdout,'stderr':r.stderr}
    if not r.returncode:
        rec['olean_sha256']=hashlib.sha256((directory/'ConditionalRaw.olean').read_bytes()).hexdigest()
    a.receipt.write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps(rec))
    raise SystemExit(r.returncode)
if __name__=='__main__': main()
