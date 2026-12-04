"""Exercise the fixed-output decision, including an actual infinite family."""
import json
from fractions import Fraction
from fixed_output import decide

cases = {"known_infinite":["0","1/10"], "borrowed_triangular":["0","-1/2","1/2"],
         "nonintegral":["1/10","1"], "simple_triangular":["0","1/2","1/2"],
         "historical_signed":["1","3","1/2","1","6","0","1","2","1/2"]}
results={key:decide(q) for key,q in cases.items()}
assert results["known_infinite"]["families"] == [
    {"length_slope":2,"length_offset":0,"leading_digit":2,"root_low_to_high":["1","-4"]}]
assert all(not v["infinite"] for k,v in results.items() if k!="known_infinite")
for k in range(1,51):
    x=10**k
    y=1-4*x
    m=(y*y-9)//72
    n=(abs(y)//3-1)//2
    assert y*y==9*(8*m+1)
    assert m==n*(n+1)//2
    assert str(m)=="2"*k+"1"*k
    assert int("".join(str(abs(int(a)-int(b))) for a,b in zip(str(m),str(m)[1:])))==x//10
print(json.dumps({"decisions":results,"ordinary_infinite_control_checks":50},indent=2))
