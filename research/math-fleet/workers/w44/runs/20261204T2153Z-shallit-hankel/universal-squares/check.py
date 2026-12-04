"""Exact small tables used in the induction, without a long prefix or an external dependency."""
import json
import re

images=dict(zip('1234',('12','23','14','32')))
def block(word, depth):
    for _ in range(depth):
        word=''.join(images[x] for x in word)
    return word

pairs=set(images.values())
while True:
    closed=pairs|{images[x][-1]+images[y][0] for x,y in pairs}
    if closed==pairs: break
    pairs=closed
assert all({w[i:i+2] for i in range(len(w)-1)}==pairs for c in images for w in [block(c,5)])
eight=[block(c,3) for c in images]
assert max(len(w) for b in eight for w in re.findall('[23]+',b))==5
assert max(len(re.match('[23]*',b)[0]) for b in eight)==2
assert max(len(re.search('[23]*$',b)[0]) for b in eight)==3
rows={}
for q in (1,3,5):
    factors={b[i:i+2*q+1] for pair in pairs for b in [block(pair,4)] for i in range(16)}
    candidates=sorted(v for v in factors if (v[0],v[q],v[-1])==('4','1','3'))
    assert not any(v[1:q]==v[q+1:-1] for v in candidates)
    rows[q]={'factor_count':len(factors),'candidate_words':candidates}
print(json.dumps({'eight_blocks':eight,'legal_pairs':sorted(pairs),'odd_phase_candidates':rows},indent=2))
