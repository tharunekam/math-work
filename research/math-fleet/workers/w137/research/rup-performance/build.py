"""Rebuild the measured RUP candidates from the hashed public worker source."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import argv,executable
import json

root=Path(__file__).resolve().parent
leaf,original,out=argv[1:]
original=Path(original).resolve();out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
record=json.loads((root/'manifest.json').read_bytes())[leaf]
assert sha256(original.read_bytes()).hexdigest()==record['source_sha256']

def command(script,*args):
    run([executable,str(root/script),*map(str,args)],check=True)

tight=out/'tight.lean'
command('pack2.py',original,tight,'--group','32')
command('verify_tables.py',original,tight,out/'tables.json')
for name,target in record['candidates'].items():
    prior=tight
    if name=='DirectH3':
        prior=out/'fused.lean';command('fuse.py',tight,prior,'W137')
    dest=out/(name+'.lean')
    command('huffman.py',original,prior,dest,out/(name+'.json'))
    assert dest.stat().st_size==target['final_bytes'] and sha256(dest.read_bytes()).hexdigest()==target['sha256']
