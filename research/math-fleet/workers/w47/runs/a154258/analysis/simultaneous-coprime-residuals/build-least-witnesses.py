"""Build each finite least-factor group and safely resume after executor pressure."""
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path


def run(directory, checker, lean):
    units = ["LeastAt1070"] + [f"LeastWitness{n}" for n in range(1071,1158,4)] + ["LeastWitnessCutoff"]
    for unit in units:
        source = directory/(unit+'.lean')
        interface = directory/(unit+'.olean')
        receipt = directory/(unit+'.receipt.json')
        if receipt.exists() and interface.exists():
            data = json.loads(receipt.read_text())
            if (data['exit']==0 and data['sourceSHA256']==hashlib.sha256(source.read_bytes()).hexdigest()
                and data['oleanSHA256']==hashlib.sha256(interface.read_bytes()).hexdigest()):
                continue
        attempts = 0
        while True:
            result = subprocess.run([sys.executable,str(checker),str(directory),unit,str(lean)])
            if result.returncode==0:
                break
            if result.returncode not in (247,137,-9):
                raise SystemExit(result.returncode)
            attempts += 1
            time.sleep(min(30,attempts*3))


if __name__=='__main__':
    run(*(Path(arg).resolve() for arg in sys.argv[1:]))
