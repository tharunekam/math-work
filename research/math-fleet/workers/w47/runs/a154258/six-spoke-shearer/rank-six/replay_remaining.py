"""Reproduce every previously failing six-tuple not in the first five-case replay."""
import argparse,hashlib,json,subprocess,sys
from fractions import Fraction
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--generate-only',action='store_true');args=p.parse_args()
old=Path('coupled_latest_receipt.json');first=Path('target_coupled_receipt.json')
assert hashlib.sha256(old.read_bytes()).hexdigest()=='a647ad7abc6dd44d49648b26fcf5ea9f40e242d578d4c5b3d8f3cecb4b010ff0'
assert hashlib.sha256(first.read_bytes()).hexdigest()=='16ebe52de68a0154e61dafd91f2f6ce35b4fdb8bfe1490fac45b0d22db58bb5f'
J=json.loads(old.read_text());F=json.loads(first.read_text());done={(r['parity'],tuple(r['U'])) for r in F};bad={(r['parity'],tuple(r['U'])) for r in J if Fraction(r['minima'][18+r['parity']])<=0};assert done<=bad
T=sorted(bad-done);even=[u for u in T if u[0]==0];odd=[u for u in T if u[0]==1];assert len(even)==8 and len(odd)==16
jobs=[('odd_remaining',odd,'becba1a9e158e6986297073d1e80cd844108c2ce959529288f0c4f4cc9d35d26'),('even_remaining_0',even[:2],'ca92c49f57b526c12c1b9780753de862d354e6fb5db919466cbcfc612730a4c4'),('even_remaining_1',even[2:4],'e4322f6e27375a07d3641cb8301e0c62f027c76309c28f87521074ec5a27b8aa'),('even_remaining_2',even[4:6],'a9f7cccdb2f15eef3e239ee26667083e1aeeac609f4ba5586f04115d461cbd8d'),('even_remaining_3',even[6:8],'1830274907e78eec4edb72648d0046969a89df69b99047faa041980a8ba87182')]
for name,tuples,digest in jobs:
 for kind in ('coupled','expanded'):
  s=Path(f'target_{kind}_min.py').read_text();a=s.index('TARGET=');b=s.index('\nC={}',a);s=s[:a]+'TARGET='+repr(set(tuples))+s[b:];s=s.replace('target_coupled_receipt.json',name+'_receipt.json')
  if kind=='coupled':s=s.replace("rr=[r for r in records if r['parity']==p]; print", "rr=[r for r in records if r['parity']==p];\n if not rr:continue\n print")
  file=Path(f'{name}_{kind}.py')
  if file.exists():assert file.read_text()==s,(name,kind)
  else:file.write_text(s)
  if not args.generate_only:
   with open(f'{name}_{kind}.log','w') as log:subprocess.run([sys.executable,str(file)],stdout=log,check=True)
 assert hashlib.sha256(Path(name+'_receipt.json').read_bytes()).hexdigest()==digest
 F.extend(json.load(open(name+'_receipt.json')))
D={(r['parity'],tuple(r['U'])):r for r in F};assert len(D)==len(F)==29 and set(D)==bad
for p in (0,1):
 k=18+p;R=[D.get((p,tuple(r['U'])),r) for r in J if r['parity']==p];passed=sum(Fraction(r['minima'][k])>0 for r in R);assert passed==(21,16)[p]
 print('parity',p,'supports',k,'passed',passed,'minimum',min(Fraction(r['minima'][k]) for r in R),'unresolved',[(r['U'],r['minima'][k]) for r in R if Fraction(r['minima'][k])<=0])
rows=sum(len(r['rows']) for r in F);assert rows==937
print('All prior failing tuples',len(F),'rows',rows,'endpoints per replay',rows*32768)
