"""Finish each immutable RREF interval independently and commit the two outputs by file rename."""
from pathlib import Path
import json,subprocess,os,sys,hashlib,struct,tempfile
r=int(sys.argv[1]);dest=Path('ten-charts');dest.mkdir(exist_ok=True)
# At codimension three, rank-seven has m=2 or m=3, rank-eight and rank-nine only m=3.
from math import comb
count={7:comb(7,2)+comb(7,3),8:comb(8,3),9:comb(9,3)}[r];step=int(sys.argv[2]) if len(sys.argv)>2 else 8
for lo in range(0,count,step):
 hi=min(count,lo+step);prefix=f'{r}-{lo:03}-{hi:03}';receipt=dest/(prefix+'.json')
 if receipt.exists():
  obj=json.loads(receipt.read_text())
  for f,h in obj['sha256'].items():assert hashlib.sha256((dest/f).read_bytes()).hexdigest()==h
  continue
 with tempfile.TemporaryDirectory(dir=dest) as td:
  td=Path(td);names=[prefix+'.tsv',prefix+'.bin'];ss=td/names[0];pp=td/names[1]
  proc=subprocess.run(['./ten-chart','standard-ten.txt',str(ss),str(pp),str(r),'3',str(lo),str(hi)],check=True,capture_output=True,text=True)
  records=[list(map(int,l.split())) for l in ss.read_text().splitlines()];assert pp.stat().st_size==16*sum(a[6] for a in records)
  h={f:hashlib.sha256((td/f).read_bytes()).hexdigest() for f in names}
  for f in names:os.replace(td/f,dest/f)
  detail=dict(rank=r,first=lo,last=hi,sha256=h,signed_inputs=len(records),positive=sum(a[6] for a in records),stderr=proc.stderr)
  (td/'receipt.json').write_text(json.dumps(detail)+'\n');os.replace(td/'receipt.json',receipt)
  print(prefix,detail['positive'],flush=True)
