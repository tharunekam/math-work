from itertools import combinations
from pathlib import Path
from subprocess import run
import time,hashlib,json
import sys
V=range(5);ts=list(combinations(V,3));fs=[tuple(ts.index(t) for t in combinations(q,3)) for q in combinations(V,4)]
# Only one order-five optimum; include all labels to avoid assuming that classification.
seeds=[''.join('1' if m>>i&1 else '0' for i in range(10)) for m in range(1024) if m.bit_count()==7 and not any(all(m>>i&1 for i in q) for q in fs)]
Path('s5').write_text('\n'.join(seeds)+'\n')
report=[]
for n,minEdges,maxEdges in [(6,13,14),(7,22,23),(8,35,36),(9,52,54),(10,74,75),(11,101,102),(12,134,136),(13,174,174),(14,221,221)]:
 if n>int(sys.argv[1]):break
 out=[]
 for k in range(minEdges,maxEdges+1+int(n<14)):
  path=f's{n}e{k}';start=time.monotonic();p=run(['./orbits',str(n-1),str(k),sys.argv[2],f's{n-1}',path],capture_output=True,text=True)
  elapsed=round(time.monotonic()-start,3)
  print(p.stderr.strip(),'wall',elapsed,flush=True)
  if p.returncode:sys.exit(p.returncode)
  b=Path(path).read_bytes(); rows=b.decode().splitlines(); report.append(dict(n=n,k=k,classes=len(rows),sha256=hashlib.sha256(b).hexdigest(),elapsed=elapsed,trace=p.stderr.strip()))
  Path('receipt.json').write_text(json.dumps(report,indent=2)+'\n')
  if n<14 and k>maxEdges and rows: raise RuntimeError(f'Positive one-edge excess at n={n}')
  out+=rows
 Path(f's{n}').write_text('\n'.join(out)+'\n')
