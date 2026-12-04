"""Independent replay of the actual rational sum, directly from saved witnesses."""
from fractions import Fraction
from pathlib import Path
import hashlib, json, math
root=Path(__file__).resolve().parent
source=root/'bases/verified.json'
data=json.loads(source.read_text())
assert set(map(int,data)) == set(range(11,129))
max_denominator_bits=0
for key,w in data.items():
    n=int(key);p=w['path']
    assert len(p)==n and len(set(p))==n and min(p)==1 and max(p)==n
    assert p[0]==n-1 and p[-1]==n
    value=Fraction(0)
    for a,b in zip(p,p[1:]):
        assert a!=b
        value += Fraction(1,a*a-b*b)
        max_denominator_bits=max(max_denominator_bits,value.denominator.bit_length())
    assert value==0
receipt={'scope':'finite exact rational witnesses with consecutive maximum endpoints',
 'target':'mo-316208','interval':[11,128],'count':len(data),'missing':[],
 'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
 'independent_replay':'pass','max_intermediate_denominator_bits':max_denominator_bits,
 'kernel_checked':False,'full_original_theorem':False}
(root/'bases-independent-review.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
