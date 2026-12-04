"""Recover all registered index triples and divisor bit lengths from an independently audited certificate."""
from collections import Counter
import json
from math import comb
from pathlib import Path
import sys
from verify_candidate import audit, fib_pair

cert=json.loads(Path(sys.argv[1]).read_text())
audit(cert)
n=cert['n']
rows=cert['offset_certificate']
target={x for x,k in rows if k=='prime'}
reps=[]
s=2
while (f:=fib_pair(s)[0])<=n-3:
    t=1
    while (c:=comb(2*t,t)//(t+1))<=n-3-f:
        if f+c in target:reps.append({'s':s,'t':t,'F_s':f,'C_t':c,'p':n-f-c})
        t+=1
    s+=1
divisors=[d for _,d in rows if isinstance(d,int)]
out={'n':n,'a(n)':len(reps),'representations':reps,'eligible_distinct_shifts':len(rows),'composite_residuals':len(divisors),'largest_stored_divisor':max(divisors,default=None),'proper_divisor_bit_length_histogram':dict(sorted(Counter(x.bit_length() for x in divisors).items()))}
print(json.dumps(out,indent=2))
