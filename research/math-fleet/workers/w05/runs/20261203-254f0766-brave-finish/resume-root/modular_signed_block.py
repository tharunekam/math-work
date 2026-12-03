"""Generate and independently replay one finite signed-binary block certificate."""
from pathlib import Path
import hashlib, json

bits, budget = 11, 3
modulus = 1 << bits
masks = [n for n in range(modulus) if n.bit_count() <= budget]
witnesses = [None] * modulus
for positive in masks:
    for negative in masks:
        # Common digits cancel and never improve the objective.
        if positive & negative:
            continue
        residue = (positive - negative) % modulus
        key = (positive.bit_count()+negative.bit_count(),
               max(positive.bit_count(),negative.bit_count()),
               max(positive.bit_length(),negative.bit_length()),positive,negative)
        old = witnesses[residue]
        if old is None or key < old[0]:
            witnesses[residue] = (key,positive,negative)
missing = [n for n,w in enumerate(witnesses) if w is None]
if missing:
    raise SystemExit('Uncovered residues: '+repr(missing))
rows = [[w[1],w[2]] for w in witnesses]

# Independent bit extraction and exact integer carry checks.
def positions(n):
    result=[]
    i=0
    while n:
        n, bit=divmod(n,2)
        if bit: result.append(i)
        i+=1
    return result

for residue,(positive,negative) in enumerate(rows):
    p,n=positions(positive),positions(negative)
    assert len(p)<=budget and len(n)<=budget
    assert set(p).isdisjoint(n)
    assert all(0<=i<bits for i in p+n)
    assert sum(2**i for i in p)-sum(2**i for i in n)==positive-negative
    carry=(residue-(positive-negative))//modulus
    assert carry in (0,1)
    assert residue == positive-negative + carry*modulus
    # The incoming-carry-one boundary is the same residue zero with carry one.
    if residue==0:
        assert modulus == positive-negative+modulus

root=Path(__file__).parent
table=root/'signed-block-11-3.json'
table.write_text(json.dumps({'bits':bits,'per_sign_budget':budget,'witnesses':rows},separators=(',',':'))+'\n')
receipt={'status':'finite exact computation replayed by distinct bit extraction',
    'scope':'Every residue modulo 2^11 is a disjoint signed binary mask with at most3 positive and3 negative bits within positions0..10.',
    'residues':modulus,'missing':0,'mask_count':len(masks),
    'max_positive_count':max(p.bit_count() for p,n in rows),
    'max_negative_count':max(n.bit_count() for p,n in rows),
    'carry_values':sorted({(r-p+n)//modulus for r,(p,n) in enumerate(rows)}),
    'certificate':table.name,'certificate_sha256':hashlib.sha256(table.read_bytes()).hexdigest(),
    'lean_checked':False,'full_root_solved':False,
    'infinite_concatenation':'Requires a separate induction with carry0/1 and a precise top-boundary argument; not inferred solely from the finite table.'}
(root/'signed-block-11-3-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
