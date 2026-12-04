"""Replay the two disjoint CRT searches, compare inputs and output, and audit both certificates."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

root=Path(__file__).resolve().parent
def digest(data):
    return sha256(data).hexdigest()

with tempfile.TemporaryDirectory() as tmp:
    build=Path(tmp)
    for name in ['best_wheels','variable_wheels']:
        subprocess.run(['g++','-std=c++20','-O3','-march=native',str(root/(name+'.cpp')),'-o',str(build/name)],check=True)
    for row in json.loads((root/'generation.json').read_text())['runs']:
        raw=subprocess.check_output([build/'best_wheels',*row['best_wheels_arguments']])
        assert digest(raw)==row['wheel_json_sha256']
        tsv=(''.join(' '.join(map(str,t))+'\n' for t in json.loads(raw)['leaders'])).encode()
        assert digest(tsv)==row['wheel_tsv_sha256']
        table=build/(row['region']+'.tsv')
        table.write_bytes(tsv)
        args=[str(table) if item=='{tsv}' else item for item in row['variable_search_arguments']]
        ret=subprocess.run([build/'variable_wheels',*args],check=True,capture_output=True)
        base='variable-'+row['region']+'3'
        assert ret.stdout==(root/(base+'.jsonl')).read_bytes()
        assert ret.stderr==(root/(base+'.log')).read_bytes()
    for n in [166783506456973,923076444540835]:
        cert=root/('certificate-'+str(n)+'.json')
        subprocess.run(['python3',root/'verify_candidate.py','audit',cert],check=True)
        report=subprocess.check_output(['python3',root/'witness_report.py',cert])
        assert report==(root/('witnesses-'+str(n)+'.json')).read_bytes()
