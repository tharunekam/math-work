"""Compare exact j values with the previously normalized Rubinstein and Elkies sources."""
import ast,csv,gzip,hashlib,io,json,subprocess
from fractions import Fraction as F
from pathlib import Path
p=Path(__file__).resolve().parent
g=p/'../../dec5-lanes/meta.git'
# Immutable commit resolved from the audit's locally fetched W10 branch.
ref='26283eacd22d311bce2398c3cf34b818831c22f5'
base='research/math-fleet/workers/w10/runs/20261204T0458Z-mo511399-six-square-values/independent-route/'
targets={F(v['j']) for v in json.loads((p/'transport.json').read_text())['split_roots'] if v['selected']}
assert len(targets)==13
sources=[]
for name in ['Z2xZ2','Z4xZ2','Z6xZ2']:
    path=base+'rubinstein-'+name+'.tsv.gz'
    data=subprocess.check_output(['git','--git-dir='+str(g),'show',ref+':'+path])
    rows=list(csv.DictReader(io.StringIO(gzip.decompress(data).decode()),delimiter='\t'))
    num=0
    for row in rows:
        a1,a2,a3,a4,a6=ast.literal_eval(row['a_invs'])
        b2=a1*a1+4*a2;b4=2*a4+a1*a3;b6=a3*a3+4*a6
        b8=a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
        delta=-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
        j=F((b2*b2-24*b4)**3,delta)
        num+=j in targets
    sources.append(dict(path=path,sha256=hashlib.sha256(data).hexdigest(),rows=len(rows),target_j_matches=num))
elkies=[]
for t in range(2,9):
    a=(8*t-1)*(32*t+7);b=8*(t+1)*(15*t-8)*(31*t-7)
    R,S=a*a-16*b,a*a
    elkies.append(F(256*(R*R-R*S+S*S)**3,R*R*S*S*(R-S)**2) in targets)
assert not any(elkies) and not any(v['target_j_matches'] for v in sources)
print(json.dumps(dict(research_commit=ref,targets=len(targets),sources=sources,elkies_parameters=[2,3,4,5,6,7,8],elkies_matches=sum(elkies)),indent=2))
