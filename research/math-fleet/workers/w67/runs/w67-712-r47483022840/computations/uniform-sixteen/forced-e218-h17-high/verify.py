"""Reproduce the 173/174 maximum-deletion exclusions for fourteen colours."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
def run(args, **kwargs):
    return subprocess.run([str(a) for a in args], capture_output=True, check=True, **kwargs)
def digest(data):
    return hashlib.sha256(data).hexdigest()
def main():
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        run(['cc','-O3',ROOT/'joint-filter.c','-o',work/'filter'])
        for source,target in [('enumerate_conflicts.cpp','orient'),('restore.cpp','restore')]:
            run(['g++','-O3','-std=c++20',ROOT/source,'-o',work/target])
        report={}
        for q,count,surv in [(173,13577,1461),(174,138,0)]:
            old=gzip.decompress((ROOT/f'ordinary{q}.gz').read_bytes())
            assert len(old.splitlines())==count
            test=run([work/'filter',13,48,17],input=old)
            assert len(test.stdout.splitlines())==surv
            (work/f'eligible{q}').write_bytes(test.stdout)
            report[f'ordinary{q}']={'input':digest(old),'eligible':digest(test.stdout),'checker':test.stderr.decode().strip()}
        with (work/'eligible173').open('rb') as f:
            rows=run([work/'orient',96,work/'rows.tsv'],stdin=f)
        data=(work/'rows.tsv').read_bytes()
        assert len(data.splitlines())==10266 and digest(data)=='486360ea76197b1f91ffdc63004eca0f342510ae7ff84eb95c5858b7b4918dd9'
        for row in data.splitlines():
            dest=[int(a).bit_count() for a in row.split()[1:]]
            assert sum(dest)==57 and 286-173-sum(d*(d-1)//2 for d in dest)==15
        result=run([work/'restore',work/'eligible173',work/'rows.tsv',work/'children'])
        assert result.stdout==b'rows=10266 incoming=0 outgoing=0 repairs=0 valid=0 distinct_words=0\n'
        assert not (work/'children').read_bytes()
        report['directions']={'assignment_sha256':digest(data),'statistics_sha256':digest(rows.stdout),'assignments':10266,'arcs':57,'holes':15}
        report['restoration']=result.stdout.decode().strip()
        projection=run(['node',ROOT/'evidence-prefix.cjs'])
        report['E334_H23_projection']=[json.loads(x) for x in projection.stdout.splitlines()]
        print(json.dumps(report,indent=2))
if __name__=='__main__':
    main()
