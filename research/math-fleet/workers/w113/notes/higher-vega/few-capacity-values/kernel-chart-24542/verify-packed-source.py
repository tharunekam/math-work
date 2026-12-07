"""Compare every five-bit digit and every integer rule weight to the original physical certificate."""
import json,re
from pathlib import Path
d=Path(__file__).resolve().parent
record=json.loads((d.parent/'physical-schur-chart-24542.json').read_bytes())
assert (record['mask'],record['root'],record['route'])==(24542,7,[7,54,49,1,9])
source=(d/'CompactPhysicalData.lean').read_text()
n=12
def unpack(number,count):
    assert 0<=number<32**count
    return [(number >> (5*i)) & 31 for i in range(count)]
def array(pattern):
    return list(map(int,re.findall(r'\d+',re.search(pattern,source,re.S)[1])))
cap=int(re.search(r'def capacityCode : Nat := (\d+)',source)[1])
assert unpack(cap,17*n)==[x for ray in record['rays'] for x in ray]
weights=array(r'def weightTable : Array Int := #\[(.*?)\]')
actual=array(r'def halfCodes : Array Nat := #\[(.*?)\]')
assert weights==[int(t['weight'])for t in record['portfolio_terms']]
assert len(actual)==len(weights)==19
for packed,t in zip(actual,record['portfolio_terms']):
    halves=[]
    for v,code in zip(record['rays'],t['endpoint'],strict=True):
        mask,pivot=divmod(code,n+1);assert 0<=mask<1<<n and not(mask>>pivot&1)
        y=[2*a*(mask>>k&1)for k,a in enumerate(v)]
        if pivot<n:y[pivot]=sum(v)-sum(y)
        assert sum(y)==sum(v) and all(0<=a<=2*b for a,b in zip(y,v));halves.extend(y)
    assert unpack(packed,17*n)==halves
print('Compared 204 capacities, 19 positive rule weights, and 3,876 selected coordinates against the original physical chart.')
