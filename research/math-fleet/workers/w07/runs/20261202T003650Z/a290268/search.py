from collections import defaultdict
import json, sys, time

limit = int(sys.argv[1]) if len(sys.argv)>1 else 300
c = {(0,0):1}
start=time.monotonic()
for n in range(limit+1):
    predicted=(n*n+2*n+2-(n%2)*(1+2*((n+1)//8)))//2
    if len(c)!=predicted:
        print(json.dumps({'counterexample':n,'actual':len(c),'predicted':predicted}),flush=True)
        with open('a290268_counterexample.json','w') as f:
            json.dump({'n':n,'actual':len(c),'predicted':predicted,'coefficients':[[i,j,v] for (i,j),v in sorted(c.items())]},f)
        break
    if n%25==0:
        print(json.dumps({'n':n,'terms':len(c),'seconds':round(time.monotonic()-start,2)}),flush=True)
    d=defaultdict(int)
    for (i,j),v in c.items():
        d[i+1,j]+=v
        d[i+1,j+1]+=2*v
        d[i-1,j]+=i*v
        if j: d[i-1,j-1]+=j*v
    c={k:v for k,v in d.items() if v}
else:
    print(json.dumps({'checked_through':limit,'counterexample':None}),flush=True)
