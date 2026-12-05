"""Check every tuple with exact integer factorials and validate all 1,525,739 covered pairs."""
from pathlib import Path
import hashlib, json, math
here=Path(__file__).resolve().parent
raw=(here/'triangle-intervals.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='8d8503b9828852f5f8dcdc5d10a6abba674a11210f1139959422f233de16ff96'
rows=json.loads(raw);checked=0;count=0;max_prime=0
for g,_,start,_,cap,table,_ in rows:
    previous=start-1
    for lo,hi,a,b in table:
        L=2*((b//3-1)//2)+1;e=b-3*L;fact=math.factorial(a)
        assert previous<lo<=hi<=cap and 2<=a and L%2==1 and 0<=e<=5
        assert 3*L+e==b and a*b+1<=lo<=hi<=a*b+1+L
        assert g<(a-1)*b and g<2*a*L and math.gcd(a*b-g,fact)==1
        assert all((a*b-g)%i for i in range(2,a+1))
        for c in range(lo,hi+1):
            m=c-g;d=c-1-a*b;assert 0<=d<=L and c==a*(3*L+e)+d+1
            assert 3*L+e+d+1<m and a*(L+e)+d+1<m and m-1-d==a*b-g
        count+=hi-lo+1;checked+=1;max_prime=max(a,max_prime);previous=hi
assert (checked,count)==(5184,1525739)
record={'input_sha256':hashlib.sha256(raw).hexdigest(),'intervals':checked,'distinct_covered_gap_color_pairs':count,
        'maximum_triangle_size':max_prime,'source_generator':'make_interval_rows.py','raw_tuple_order_and_fields':'JSON gap then [lo, hi, a, b]'}
(here/'independent-intervals.json').write_text(json.dumps(record,indent=2)+'\n');print(record)
