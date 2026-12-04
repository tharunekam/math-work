"""Bind every sieve input to the published transfer/strict and full Selmer certificates."""
import ast,json,re
from pathlib import Path
P=Path(__file__).resolve().parent;R=P.parents[1]
v={k:ast.literal_eval(s) for k,s in re.findall(r'^(\w+)=(.+);$',(P/'input.gp').read_text(),re.M)}
B=R/'search2/ratio2-steinberg-arithmetic/selmer-local'
r=json.loads((B/'local_result.json').read_text())[1];q=json.loads((B/'twist7_extra.json').read_text());d=json.loads((R/'root/good-prime-transfer/verified.json').read_text())
assert r['twist']==q['twist']==7
assert r['matching_basis']==v['matchBasis'] and r['mixed_complement']==[[v['mixedMatch'],q['projected_unit_mask']]]
assert q['images_zero_based_indices']==v['nonmatchImages'] and len(v['nonmatchImages'])==281
assert len(v['eligiblePrimes'])==34 and v['eligiblePrimes']==d['full_vanishing']
assert v['matchBasis'][4]^v['matchBasis'][6]==3654144
print('verified: 34 strict-zero rational primes, seven matching basis masks, the independent mixed class of 281 factors, and opposite-branch matching mask 3654144')
