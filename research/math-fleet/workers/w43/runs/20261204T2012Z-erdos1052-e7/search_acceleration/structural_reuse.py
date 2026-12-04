"""Count identical candidate-generation states in the complete numerical tree.
A key deliberately omits prefix abundance. Equal keys alone are insufficient
to reuse a proof since the upper and lower arithmetic tests also use abundance.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import time
here=Path(__file__).resolve().parent
gen=here.parent/'generator'
sys.path.insert(0,str(gen))
from complete_high_trace import Trace,sha_file
from sharp_model_base import valuation3
t=Trace()
t.load()
start=time.monotonic()
counts=Counter()
sizes=Counter()
leaf_keys=set()
nonleaf_keys=set()
quantized=Counter()
maxima={}
stack=[]
for i in range(t.n):
    while stack and i>=stack[-1][0]:stack.pop()
    if not stack:
        N=3
        S,Z=24*138*548,23*137*547
        O=()
        capacity=7-valuation3(S)
        seed=False
    else:
        _,oldO,oldC,oldSeed,oldS,oldZ=stack[-1]
        p=t.incoming[i]
        N=p+1
        O=tuple(q for q in oldO if (p+1)%q)
        if p!=547 and all((q+1)%p for q in (23,137,547)):
            O=(p,)+O
        capacity=oldC-valuation3(p+1)
        seed=oldSeed or (p%3==2 and p%2097152==1)
        S,Z=oldS*(p+1),oldZ*p
    stack.append((i+t.count[i],O,capacity,seed,S,Z))
    key=(O,capacity,seed,N)
    counts[key]+=1
    sizes[key]+=t.count[i]
    if t.degree[i]:
        nonleaf_keys.add(key)
    else:leaf_keys.add(key)
    gap=2*2187*Z-2188*S
    assert gap>0
    den=2188*S
    exponent=den.bit_length()-gap.bit_length()
    mantissa=((gap << max(0,exponent+4))//den) if exponent>=-4 else (gap//(den << (-4-exponent)))
    quantized[(key,exponent,mantissa)]+=1
    maxima[key]=max(t.count[i],maxima.get(key,0))
result={'scope':'Exact equality of structural inputs; prefix abundance remains a separate necessary proof parameter.',
        'full_trace_sha256':t.cp['trace_chain'],'nodes':t.n,'unique_structural_states':len(counts),
        'leaf_keys':len(leaf_keys),'nonleaf_keys':len(nonleaf_keys),'both':len(leaf_keys&nonleaf_keys),
        'with_quantized_abundance_gap':len(quantized),'multiplicity_histogram':dict(Counter(counts.values())),
        'top_repeated':[(str(k),n,maxima[k]) for k,n in counts.most_common(12)],
        'generator_source':sha_file(Path(__file__)),'elapsed_seconds':time.monotonic()-start}
(here/'structural_reuse.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['nodes','unique_structural_states','nonleaf_keys','both','with_quantized_abundance_gap','elapsed_seconds']}))
