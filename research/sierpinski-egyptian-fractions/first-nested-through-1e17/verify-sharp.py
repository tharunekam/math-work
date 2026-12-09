"""Verify every positive denominator and the certified optimality of the bound 179."""
from pathlib import Path
from collections import Counter
import csv
import gzip
import hashlib
import io
import json
import math
import sys

old=Path(sys.argv[1]);prefix=Path(sys.argv[2])
history=gzip.decompress(old.read_bytes())
assert hashlib.sha256(history).hexdigest()=='7d784df4aaa06db11518f8825ead42702686371cdfe1acfc773a39c5409d4fda'
data=gzip.decompress(prefix.with_suffix('.csv.gz').read_bytes())
report=json.loads(prefix.with_suffix('.json').read_bytes())
assert hashlib.sha256(data).hexdigest()==report['rowsSHA256']
expected=[int(r['k']) for r in csv.DictReader(io.StringIO(history.decode('ascii')))]
positive=[];counts=Counter()
for row in csv.DictReader(io.StringIO(data.decode('ascii'))):
    k,F,q=(int(row[name]) for name in ('k','F','q'))
    p=278460*k+1; f=5*((p+F)//5)-p
    assert f==F and 0<F<=179 and q>1
    x=(p+F)//5
    assert x%q==0 and (q+1)%F==0
    v=x//q;s=(q+1)//F;y=s*p*v;z=q*y
    assert 5*x<=3*p and 0<x<y<z and 5*x*y*z==p*(x*y+x*z+y*z)
    positive.append((k,p,F,q));counts[F]+=1
assert [r[0] for r in positive]==expected
assert {str(k):v for k,v in counts.items()}==report['upper_histogram']
peaks=[r for r in positive if r[2]==179]
assert len(peaks)==1 and peaks[0][1]==8052743820581461
prime_records=report['prime_proofs'];checked=set()
def prime(n):
    if n in checked:return True
    record=prime_records[str(n)]
    if n==2:assert record=={}
    else:
        assert n>2;parts=[(int(p),e) for p,e in record['factors']]
        assert all(1<p<n and isinstance(e,int) and e>0 and prime(p) for p,e in parts)
        assert len(parts)==len(set(p for p,_ in parts)) and math.prod(p**e for p,e in parts)==n-1
        a=int(record['base']);assert 1<a<n and pow(a,n-1,n)==1
        assert all(math.gcd(pow(a,(n-1)//p,n)-1,n)==1 for p,_ in parts)
    checked.add(n);return True
p=peaks[0][1];num_divisors=0
assert [x['F'] for x in report['negative_factors']]==list(range(4,179,5))
for row in report['negative_factors']:
    F=row['F'];x=(p+F)//5
    assert x==int(row['x']) and 5*x==p+F
    factors=[(int(q),e) for q,e in row['prime_factors']]
    assert all(prime(q) and e>0 for q,e in factors)
    assert len(factors)==len(set(q for q,e in factors))
    assert math.prod(q**e for q,e in factors)==x
    divs=[1]
    for q,e in factors:divs=[d*q**j for d in divs for j in range(e+1)]
    assert all((d+1)%F for d in divs)
    assert len(set(d%F for d in divs))==row['reachable_residues']
    num_divisors+=len(divs)
assert checked==set(map(int,prime_records))
print(json.dumps({'upper_rows':len(positive),'sharp_uniform_offset':179,'second_largest_supplied_offset':max(F for F in counts if F<179),'unique_extremizer':str(p),'critical_choice':{'a':str(peaks[0][3]),'x':str((p+179)//5)},'excluded_smaller_offsets':len(report['negative_factors']),'certified_prime_nodes':len(checked),'explicit_divisors_tested_in_negative_proof':num_divisors,'all_unit_denominator_triples_strictly_ordered':True,'rows_sha256':report['rowsSHA256']},indent=2))
