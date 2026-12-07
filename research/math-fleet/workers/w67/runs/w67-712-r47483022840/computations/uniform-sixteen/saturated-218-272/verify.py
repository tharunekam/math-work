"""Verify both deletion sweeps, with optional parallel native replay."""
import collections
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
EMPTY = hashlib.sha256(b'').hexdigest()

def read(name):
    return gzip.decompress((ROOT/name).read_bytes())

def native(task, bins, parent, child, arc, hole):
    reference, piece = task
    with tempfile.TemporaryDirectory() as space:
        seed = Path(space)/'parents'
        seed.write_bytes(piece)
        command = [bins/reference['generator'],str(parent),str(child),str(2**64-1),seed,'-','-']
        ordinary = subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        test = subprocess.run([bins/'filter',str(parent+1),str(arc),str(hole)],stdin=ordinary.stdout,check=True,capture_output=True)
        ordinary.stdout.close()
        stats = ordinary.stderr.read()
        assert ordinary.wait()==0
        x = re.search(rb'parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=1',stats)
        y = re.fullmatch(rb'parents=(\d+) feasible=(\d+) calls=(\d+)\n',test.stderr)
        obs = [int(x[1]),int(x[2]),int(x[4]),int(y[2]),int(y[3])]
        assert obs==[reference[k]for k in ['count','ordinary_nodes','links','passing','orientation_nodes']]
        assert int(y[1])==int(x[4]) and hashlib.sha256(test.stdout).hexdigest()==reference['accepted_sha256']
    return 1

def main():
    full='--replay' in sys.argv
    report={}
    with tempfile.TemporaryDirectory() as space:
        bins=Path(space)
        for name,source in [('all','enumerate-stream'),('saturated','saturated')]:
            subprocess.run(['cc','-O3','-mpopcnt','-std=c11',ROOT/f'{source}.c',ROOT/'emit-stream.c','-o',bins/name],check=True)
        subprocess.run(['cc','-O3','-mpopcnt','-std=c11',ROOT/'joint-filter.c','-o',bins/'filter'],check=True)
        for E,n,child,arc,hole in [(220,14,272,75,26),(172,13,218,61,17)]:
            raw=read(f'ordinary{E}.gz')
            if E==220:
                q=subprocess.run([bins/'filter','14','62','26'],input=raw,check=True,capture_output=True)
                assert len(q.stdout.splitlines())==286 and raw==q.stdout
            else:
                assert hashlib.sha256(raw).hexdigest()=='ac2cf5ba652dd906422907cc0717c04f109153e5308f4aa80a66bcba960bf572'
            words=raw.splitlines(keepends=True)
            rows=[json.loads(x)for x in read(f'E{E}-journal.jsonl.gz').splitlines()]
            for r in rows:r.setdefault('generator','all')
            assert [x for r in rows for x in range(r['start'],r['start']+r['count'])]==list(range(len(words)))
            for r in rows:assert r['passing']==0 and r['accepted_sha256']==EMPTY
            if full:
                tasks=[(r,b''.join(words[r['start']:r['start']+r['count']]))for r in rows]
                with ThreadPoolExecutor(int(os.getenv('JOBS','2')))as pool:
                    assert sum(pool.map(lambda t:native(t,bins,n,child,arc,hole),tasks))==len(rows)
            report[f'E{E}']={key:sum(r[key]for r in rows)for key in ['count','ordinary_nodes','links','passing','orientation_nodes']}
            report[f'E{E}']['modes']=dict(collections.Counter(r['generator']for r in rows))
            report[f'E{E}']['journal_sha256']=hashlib.sha256(read(f'E{E}-journal.jsonl.gz')).hexdigest()
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
