import json,os,subprocess,sys
from pathlib import Path
R=Path(__file__).resolve().parent
def run(args,**kw):return subprocess.run(args,cwd=R,check=True,capture_output=True,**kw)
for source,name in [('enumerate-stream.c','enumerate-stream'),('saturated.c','saturated')]:
    run([os.getenv('CC','cc'),'-std=c11','-O3','-mpopcnt',source,'emit-stream.c','-o',name])
for source,name in [('minimal-link.cpp','minimal-link'),('fast-link.cpp','fast-link')]:
    run([os.getenv('CXX','c++'),'-std=c++20','-O3','-mpopcnt',source,'-o',name])
small=run([sys.executable,'check-saturated.py']).stdout
assert json.loads(small)==json.loads((R/'saturation-small-fast.json').read_text())
target=sorted((R/'minimal-one.words').read_bytes().splitlines())
for args in [['saturated','13','218',str(2**64-1),'one13.txt','-','-'],['minimal-link','13','218','one13.txt'],['fast-link','13','218','one13.txt']]:
    q=run([str(R/args[0]),*args[1:]]);assert sorted(q.stdout.splitlines())==target
    print(args[0],q.stderr.decode().strip(),flush=True)
print('All direct small-order completions and the eight size-218 test lifts matched.',flush=True)
