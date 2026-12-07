"""Compile the compact rough-residual witnesses sequentially and preserve the stock receipts."""
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

out, verifier, lean = (Path(s).resolve() for s in sys.argv[1:])
for unit in [f'RoughWitness{n}' for n in range(55,1158,48)]+['RoughWitnessCutoff']:
    source=out/(unit+'.lean')
    interface=out/(unit+'.olean')
    receipt=out/(unit+'.receipt.json')
    if receipt.is_file() and interface.is_file():
        info=json.loads(receipt.read_text())
        if (info.get('exit')==0 and info['sourceSHA256']==hashlib.sha256(source.read_bytes()).hexdigest()
            and info['oleanSHA256']==hashlib.sha256(interface.read_bytes()).hexdigest()):
            continue
    while True:
        run=subprocess.run([sys.executable,str(verifier),str(out),unit,str(lean)])
        if run.returncode==0:
            break
        if run.returncode not in (247,137,-9):
            raise SystemExit(run.returncode)
        time.sleep(5)
