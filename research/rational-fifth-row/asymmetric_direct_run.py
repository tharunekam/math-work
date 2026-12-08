"""Time one native direct-extension scan and verify its complete transcript."""
import argparse
import subprocess
import time
from pathlib import Path
import json
from asymmetric_direct_verify import verify

cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('--bin',type=Path,required=True)
cli.add_argument('--inputs',type=Path,required=True,help='Prefix of .in and .charts.json')
cli.add_argument('--out',type=Path,required=True,help='Prefix for .raw and .receipt.json')
cli.add_argument('lo',type=int)
cli.add_argument('hi',type=int)
a=cli.parse_args()
raw=Path(str(a.out)+'.raw')
t=time.monotonic()
with Path(str(a.inputs)+'.in').open('rb') as inp, raw.open('wb') as out:
    subprocess.run([a.bin.resolve(),str(a.lo),str(a.hi)],stdin=inp,stdout=out,check=True)
elapsed=time.monotonic()-t
r=verify(Path(str(a.inputs)+'.charts.json'),raw,a.lo,a.hi)
r['seconds']=elapsed
Path(str(a.out)+'.receipt.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r),flush=True)
