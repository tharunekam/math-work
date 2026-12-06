"""Recompute the ordinary 16-vertex extremum from the pinned predecessor rosters."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def execute(argv):
    return subprocess.run(argv,cwd=ROOT,check=True,capture_output=True,text=True)

def compare_json_lines(script, expected_name):
    expected = [json.loads(line) for line in (ROOT/expected_name).read_text().splitlines()]
    actual = [json.loads(line) for line in execute([sys.executable,script]).stdout.splitlines()]
    if actual != expected:
        raise ValueError(f'{script} differed from stored census')
    return actual

def main():
    manifest = json.loads((ROOT/'manifest16.json').read_text())
    for file,sha in manifest['files'].items():
        data=(ROOT/file).read_bytes()
        digest=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        if digest!=sha:
            raise ValueError(f'{file} differs from its Git blob')
    for source,binary in [('enumerate.c','enumerate'),('regular-cap9.c','cap9')]:
        execute([os.environ.get('CC','cc'),'-std=c11','-O3',source,'emit.c','-o',binary])
    for rec in json.loads((ROOT/'independent-high.json').read_text()):
        result=execute([str(ROOT/'enumerate'),'15',str(rec['target']),str(2**64-1),
                        'ordinary'+str(rec['parentE'])+'.txt','-',os.devnull])
        if (result.stdout,result.stderr)!=(rec['stdout'],rec['stderr']):
            raise ValueError('ordinary 274/275 parent rerun differed')
    cases=compare_json_lines('chain220.py','chain220.jsonl')
    if [r['i'] for r in cases]!=list(range(286)) or any(r['second']['links'] for r in cases):
        raise ValueError('incomplete codegree-ten exclusion')
    pruned=compare_json_lines('chain219.py','chain219.jsonl')
    ids=[i for r in pruned for i in range(r['start'],r['end'])]
    if ids!=list(range(13715)) or any(r['stages'][2]['links'] for r in pruned):
        raise ValueError('incomplete codegree-nine exclusion')
    independent=json.loads(execute([sys.executable,'crosscheck.py']).stdout)
    if independent!=json.loads((ROOT/'crosscheck.json').read_text()):
        raise ValueError('independent ordinary/pruned comparison differed')
    print(execute([sys.executable,'lower16.py']).stdout.strip())
    print('All 336-edge candidate layers are empty.')

if __name__=='__main__':
    main()
