"""Run and independently cross-check one high-prime-support campaign."""
import argparse
from pathlib import Path
import subprocess
import sys
import time

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--bin',type=Path,required=True)
p.add_argument('--input',type=Path,required=True,help='Input chart prefix')
p.add_argument('--output',type=Path,required=True,help='Result prefix')
p.add_argument('--primes',type=int,nargs='+',required=True)
p.add_argument('--extra',type=int,nargs='*',default=[],help='At least one of these primes must occur')
p.add_argument('--support',type=int,nargs=2,required=True)
a=p.parse_args()
all_primes=a.primes+a.extra
v=[str(a.bin.resolve()),*map(str,a.support),*map(str,a.primes)]
if a.extra:v+=['+',*map(str,a.extra)]
start=time.monotonic()
with Path(str(a.input)+'.in').open('rb') as src,Path(str(a.output)+'.raw').open('wb') as f:
    subprocess.run(v,check=True,stdin=src,stdout=f)
Path(str(a.output)+'.time').write_text(str(time.monotonic()-start))
subprocess.run([sys.executable,str(Path(__file__).with_name('asymmetric_support_verify.py')),
    '--raw',str(a.output)+'.raw','--time',str(a.output)+'.time','--charts',str(a.input)+'.charts.json',
    '--receipt',str(a.output)+'.receipt.json','--support',*map(str,a.support),'--primes',*map(str,all_primes),
    '--required-any',*map(str,a.extra)],check=True)
