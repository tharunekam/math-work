"""Recover the exact original worker inputs and audit their manifest from a math-work clone."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tarfile
from check_sources import WORKER, summarize

PREFIX = 'research/math-fleet/workers/w9061626/'
COFACTORS = ['Sound','Phase','Rows','Evaluation','Certificates','Oracle']


def recover(checkout, base):
    def worker_file(path):
        return subprocess.check_output(['git','-C',str(checkout),'show',WORKER+':'+PREFIX+path])
    for sub in ['sources','raw','build','cofactors']:
        (base/sub).mkdir(parents=True,exist_ok=True)
    for name in ['adaptive-seed-25.json','adaptive-seed-25.tar.gz']:
        (base/name).write_bytes(worker_file('registered-offsets/local-dictionary/'+name))
    manifest = json.loads((base/'adaptive-seed-25.json').read_bytes())
    with tarfile.open(base/'adaptive-seed-25.tar.gz') as archive:
        for mem in archive:
            if mem.isfile() and Path(mem.name).stem in manifest['modules']:
                (base/'sources'/Path(mem.name).name).write_bytes(archive.extractfile(mem).read())
    raw = worker_file('experiments/cofactor-oracle/oracle-family-checkpoint.tar.gz')
    (base/'oracle-family-checkpoint.tar.gz').write_bytes(raw)
    with tarfile.open(base/'oracle-family-checkpoint.tar.gz') as archive:
        for suffix in COFACTORS:
            name = 'Owner36Cofactor'+suffix+'.lean'
            matches = [m for m in archive.getmembers() if Path(m.name).name == name]
            if len(matches) != 1:
                raise ValueError('Missing or repeated cofactor module '+name)
            (base/'cofactors'/name).write_bytes(archive.extractfile(matches[0]).read())
    return summarize(base/'sources',base/'adaptive-seed-25.json',base/'adaptive-seed-25.tar.gz')


if __name__ == '__main__':
    cmd=argparse.ArgumentParser(description=__doc__)
    cmd.add_argument('checkout',type=Path)
    cmd.add_argument('directory',type=Path)
    a=cmd.parse_args()
    print(json.dumps(recover(a.checkout,a.directory),indent=2))
