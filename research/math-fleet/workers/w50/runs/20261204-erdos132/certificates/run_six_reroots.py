"""Rebuild the lower-root witness table and independently verify every emitted descent."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import sys

EXPECTED = '72f5670d669144aea9b28e793aa0cbe6b62be7747771fc41650964eaac6255b7'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    a = p.parse_args()
    out = a.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src = Path(__file__).resolve().parent
    inputs = ('models.tsv','reduced-sp.tsv.xz','triangle-witnesses.xz','reduced-obstructions-256.json',
              'make_witnesses.cpp','reroot_six_profiles.cpp','verify_six_reroots.py')
    for name in inputs:
        print(hashlib.sha256((src/name).read_bytes()).hexdigest(), name, flush=True)
    exclusions = [str(i['id']) for i in json.loads((src/inputs[3]).read_text())]
    (out/'excluded.txt').write_text('\n'.join(exclusions)+'\n')
    subprocess.run(['g++','-O2','-std=c++17',str(src/'reroot_six_profiles.cpp'),'-o',str(out/'reroot')],check=True)
    table = out/'rerooted.tsv'
    cmd = [str(out/'reroot'),str(src/'models.tsv'),str(out/'excluded.txt'),str(table)]
    print('+',' '.join(cmd),flush=True)
    with lzma.open(src/'reduced-sp.tsv.xz','rb') as records, subprocess.Popen(cmd,stdin=subprocess.PIPE) as job:
        shutil.copyfileobj(records,job.stdin)
        job.stdin.close()
        result = job.wait()
        if result:
            raise subprocess.CalledProcessError(result,cmd)
    digest = hashlib.sha256(table.read_bytes()).hexdigest()
    if digest != EXPECTED:
        raise ValueError('regenerated witness hash mismatch: '+digest)
    print(digest,table.name,flush=True)
    subprocess.run([sys.executable,str(src/'verify_six_reroots.py'),str(table)],check=True)


if __name__ == '__main__':
    main()
