"""Emit the two prime tables, exact arithmetic trial input, and official case tree."""
from pathlib import Path
from math import isqrt
import hashlib
import json

out = Path(__file__).resolve().parent
scout = out.parents[1] / 'next-scout-1032' / 'a185-feasibility'
width = 65536
max_index = 2500000
primes = json.loads((scout / 'dense-ps.json').read_text())
limit = isqrt((max(primes)**3 - 1)//2)
prime = bytearray([1]) * (limit+1)
prime[:2] = b'\0\0'
for k in range(2, isqrt(limit)+1):
    if prime[k]:
        prime[k*k::k] = bytes(len(prime[k*k::k]))
trials = [k for k in range(limit+1) if prime[k]]

def lean_list(name, values):
    chunks = [values[i:i+64] for i in range(0,len(values),64)]
    rows = [str(chunk) for chunk in chunks]
    return f'def {name} : List ℕ := List.flatten [\n    '+',\n    '.join(rows)+']\n'

(out/'DenseData.part').write_text('namespace A185046\n\n'+lean_list('trialDs',trials)+'\n'+lean_list('densePs',primes)+'\nend A185046\n')

exception_indices = []
for line in (scout/'sparse-tail.tsv').read_text().splitlines()[1:]:
    m,p,q = map(int,line.split())
    if p>1501:
        exception_indices.append((m-1)//2)
cubes = [(k**3-1)//2 for k in range(1,171,2)]
blocks = []
for start in range(0,max_index+1,width):
    offsets = [i-start for i in sorted(set(exception_indices+cubes)) if start<=i<start+width]
    blocks.append(dict(start=start,width=min(width,max_index-start+1),extra_offsets=offsets))
(out/'support.json').write_text(json.dumps(blocks,separators=(',',':'))+'\n')

pilot = blocks[0]
mask_expr = f'({pilot["extra_offsets"]} : List ℕ).foldl (fun m j => m ||| (1 <<< j)) 0'
parts = ''.join((out/name).read_text() for name in ['DenseData.part','DenseCore.part'])
probe = '''namespace A185046
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
set_option profiler true in
example : coveredBlock 0 (%s) = true := by decide +kernel
end A185046
''' % mask_expr
(out/'DensePilot.lean').write_text('import OMAReductions.R_oeis_a185046_R2\n'+parts+'\n'+probe)
print(json.dumps({'dense_primes':len(primes),'trial_primes':len(trials),'max_trial_bound':limit,'block_zero_extra_count':len(pilot['extra_offsets']),'blocks':len(blocks),'pilot_sha256':hashlib.sha256((out/'DensePilot.lean').read_bytes()).hexdigest()}))
