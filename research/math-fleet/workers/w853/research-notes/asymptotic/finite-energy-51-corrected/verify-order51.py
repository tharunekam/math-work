"""Cold normal entry for the repaired finite order-51 energy comparison."""
from pathlib import Path
import argparse,json,subprocess
p=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--full-inputs',action='store_true',help='also derive all 192 exact supporting planes and all 134 interval-prefix laws')
args=ap.parse_args()
def node(*params,output=None):
 return subprocess.run(['node','--max-old-space-size=384',*map(str,params)],cwd=p,check=True,stdout=output)
subprocess.run(['python3','unpack.py'],cwd=p,check=True)
node('audit-contractions.js');node('regenerate-moment-prices.js')
if args.full_inputs:
 for k in range(1,193):node('make-compact-plane.js',k)
 rows=json.loads((p/'interval-rules.json').read_bytes())
 for k,r in enumerate(rows):
  out=subprocess.check_output(['node','--max-old-space-size=128','derive-union.js',str(k)],cwd=p)
  assert json.loads(out)==r
node('check-inclusions.js')
for r in json.loads((p/'coverage.json').read_bytes())['formulaImprovedDirect']:
 l=r['L'];m=r['mode'];node('replay.js',m,l,f'{m}-{l}.json')
for l in range(80,141,2):node('replay.js','prior',l,f'prior-{l}.json')
for l in [50,54,56,58,60,62,64]:node('replay-portable-graph.js',l)
node('verify-coverage.js')
print('verified order-51 corrected scalar and graph modules')
