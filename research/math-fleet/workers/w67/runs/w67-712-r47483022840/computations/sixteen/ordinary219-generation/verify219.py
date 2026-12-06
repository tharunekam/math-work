"""Regenerate the exhaustive E219 roster, including all 343 intermediate batch hashes."""
from pathlib import Path
import gzip,hashlib,json,os,subprocess,sys
ROOT=Path(__file__).resolve().parent
def run(argv):
    return subprocess.run(argv,cwd=ROOT,check=True,capture_output=True,text=True)
def main():
    (ROOT/'ord219').mkdir(exist_ok=True)
    run([os.getenv('CC','cc'),'-std=c11','-O3','enumerate.c','emit.c','-o','enumerate'])
    run([os.getenv('CXX','c++'),'-std=c++17','-O3','unique.cpp','-o','unique'])
    log=run([sys.executable,'generate219.py']).stdout
    if log!=(ROOT/'ord219.jsonl').read_text(): raise ValueError('labelled extension receipts differ')
    result=json.loads(run([sys.executable,'normalize.py','219']).stdout)
    if result!=json.loads((ROOT/'norm219.json').read_text()): raise ValueError('type census differs')
    words=(ROOT/'ordinary219.txt').read_bytes()
    if words!=gzip.decompress((ROOT/'ordinary219.txt.gz').read_bytes()): raise ValueError('roster differs')
    counts=[json.loads(l) for l in log.splitlines()]
    print(json.dumps(dict(batches=len(counts),nodes=sum(r['nodes'] for r in counts),**result)))
if __name__=='__main__': main()
