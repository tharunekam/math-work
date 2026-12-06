# Read the five public inputs in the specified directory and emit the small
# integer tables used in both exhaustive stripe searches.
from fractions import Fraction
import hashlib
import json
import math
import sys
from pathlib import Path

def checked(name,sha):
    data=(Path(sys.argv[1])/name).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha
    return json.loads(data)

local=checked('two-exception-localized-fibers.json','04315d4c6fa6137e1b47037e54ed400424375c59')
base=checked('at-least-two-exceptional.json','22431078ae12bdd7c370562f1140cba3807bf590')
tern=checked('coupled-ternary-towers.json','6382d103323061477b479ba2b8be90c314602245')
t3=checked('two-exceptions-three.json','b32b54d384e2719d3d4bc49cf40cd3787c933605')
q5=checked('five-primary-certificates/mod55-projections.json','e719ba640636ceac2581494d3999122a991d3c57')
assert [(r['h'],r['g']) for r in q5]==[(h,g) for h in range(6) for g in range(6)]
sig=[[math.ceil(256*(Fraction(int(base['dyadic_survival'][k]),2**60)+Fraction(x-1112,4096))) for x in row] for k,row in enumerate(local['binary_prefix_lower'])]
joint=[v[0] for v in tern['joint']['cells']]
sizes=[(math.ceil(9*(Fraction(int(t3['survive']),2**72)+Fraction(c-min(joint),81**2))), min(v['r'])) for c,v in zip(joint,q5)]
Path('triple-bounds.txt').write_text('\n'.join(' '.join(map(str,row)) for row in [*sig,[v for pair in sizes for v in pair]])+'\n')
Path('mod55-supports.txt').write_text('\n'.join(' '.join(map(str,r['r'])) for r in q5)+'\n')
