"""Verify separate finite physical tests for a joint affine choice of halves."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import json
from verify_affine_selector_minimax import audit

BASE=Path(__file__).resolve().parent
raw=(BASE/'pairwise-affine-laws.json').read_bytes()
output=[]
for record in json.loads(raw):
    proof=audit(record)
    assert proof['extra_generators']==record['pair']
    certificates=proof.pop('individually_optimal_original_half_witnesses')
    counts=[Fraction(s['minimum_unordered'])for s in certificates]
    assert all(x<=Fraction(1,50)for x in counts)
    proof['distinct_pointwise_sharp']=sum(x==Fraction(1,50)for x in counts)
    proof['distinct_pointwise_strict']=sum(x<Fraction(1,50)for x in counts)
    proof['exact_pointwise_witness_json_sha256']=sha256(json.dumps(certificates,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    output.append(proof)
print(json.dumps({'input_sha256':sha256(raw).hexdigest(),'proofs':output},indent=2))
