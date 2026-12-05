"""Rebuild both rank-nine logarithm lattices and the independent arithmetic rank bounds."""
from pathlib import Path
from hashlib import sha256
import gzip,base64,json
from flint import ctx
from wide_proof import lattice
from check_archimedean_9932 import angles_and_period,verify_lattice
from recover_cover import classes
from integral_classes import kernel
from census_height import verified_model
root=Path(__file__).resolve().parent
i,r,p=json.loads((root/'wide-rank-nine-15352.json').read_bytes())
sel,S,old,_=classes(r['abc'],r['reduced']);_,vs=kernel(sel)
assert old==set(vs) and len(old)==2048 and sel['upper']==9
m=verified_model(r,9,10,150,60);rank,power=r['upper'],p['height_factor']*r['upper']+3
h1,h2=power+102,power+3;s1,s2=(rank+1)*h1+12,(rank+1)*h2+12
ctx.prec=4*(s1+170);angles,period=angles_and_period(r['abc'],r['reduced']);assert period*10**8>1
runs=[lattice(angles,s,h) for s,h in [(s1,h1),(s2,h2)]]
assert [x['scaleDigits'] for x in runs]==p['scale']
raw=json.dumps(runs,separators=(',',':')).encode();assert sha256(raw).hexdigest()==p['lattice_sha256']
for run in runs:verify_lattice(run,angles)
(root/'rank-nine-lattices.json.gz.b64').write_text(base64.b64encode(gzip.compress(raw,mtime=0)).decode()+'\n')
print('Checked rank',rank,'Selmer classes',len(old),'lattice hash',sha256(raw).hexdigest(),flush=True)
