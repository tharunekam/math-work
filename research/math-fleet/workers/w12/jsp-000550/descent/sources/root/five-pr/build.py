from pathlib import Path
import json,hashlib,shutil
R=Path(__file__).resolve().parent; S=Path('/tmp/jsp550-w12-retained-20261204/checkpoint-25'); O=Path('/tmp/jsp550-w12-retained-20261204/main-research-five');O.mkdir(exist_ok=True)
gran='408f17a86ab1276ac1752dc138a72eb2af85261f'
url='https://github.com/tharunekam/math-work/tree/'+gran+'/research/math-fleet/workers/w12/jsp-000550/'
paths={}
def source(dest,src):
 f=S/src;p=O/dest;p.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(f,p);paths[dest]=src
source('THEOREM.md','five-term/README.md')
for n,src in [('four-thirds','rank-four/README.md'),('three','ratio-three/README.md'),('two','descent/CHECKPOINT_TWENTY_THREE_REVIEW.md'),('three-halves','descent/CHECKPOINT_TWENTY_FOUR_REVIEW.md'),('last-three','five-term/UNIFORM_CUTOFF.md'),('twelve-index','five-term/FINITE_INDEX.md')]:source('proofs/'+n+'.md',src)
for n in ['IntervalDefect','SignedQuinticQuotient','ThreeHalvesCutoff','GaudronCutoff','FourThirdsIntegralLift']:
 source('lean/'+n+'.lean','lean/'+n+'.lean');source('receipts/'+n+'.json','receipts/'+n+'.lean.json');source('receipts/'+n+'.log','receipts/'+n+'.lean.log')
archives=[]
for stem in ['research-sources','additional-sources','rank-four-sources','sieve-sources','descent-sources','integral-basis-and-affine-depth-two','double-fifth-binomial-complete','three-halves-fifth-binomial-complete','disjoint-five-intervals-complete']:
 name=stem+'.tar.gz';source('archives/'+name,'reproduction/'+name);b=(O/'archives'/name).read_bytes();archives.append(dict(file=name,bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),terminal=stem in ['double-fifth-binomial-complete','three-halves-fifth-binomial-complete','disjoint-five-intervals-complete']))
(O/'archives.json').write_text(json.dumps(archives,indent=2)+'\n');shutil.copyfile(R/'verify.py',O/'verify.py')
(O/'README.md').write_text("""# Disjoint intervals of five consecutive integers have distinct LCMs

For all nonnegative integers n,m with m≥n+5, lcm(n+1,…,n+5) differs from lcm(m+1,…,m+5). Read [the theorem and proof](THEOREM.md), including the complete seven-case table. This is the unrestricted **length-five** result for JSP-000550 / Erdős 677. The arbitrary-length prize question remains open.

## How to review

Run `python3 verify.py` with Python 3.12 or later. This checks the SHA-256 of the nine archives, independently replays both exact integer lattice bounds for each of five ratios from their certified period intervals, and exhausts every integral scale in the final ranges. Compare the output to [the review receipt](verification.txt). This fast pass does not recalculate the Mordell–Weil groups, the archimedean integrals or the earlier local exclusions. Their input files, methods and independent execution receipts are in the archives and the [pinned research packet]("""+url+"""). The individual [case write-ups](proofs/) explain the validation required for each. The terminal interval certificates use finite rational error bounds, not floating-point tolerances.

The [Lean sources](lean/) and their [kernel receipts](receipts/) establish the seven-way original reduction, the signed quotient and scale identities, and finite numeric parts. They do not constitute a Lean proof of the whole five-term theorem. This research merge is not organizer acceptance or an award claim.
""")
(R/'mapping.json').write_text(json.dumps(paths,indent=2)+'\n')
