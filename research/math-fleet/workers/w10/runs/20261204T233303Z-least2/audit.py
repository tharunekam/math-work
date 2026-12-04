import hashlib, json, math, pathlib, sys
from collections import Counter
p = pathlib.Path(sys.argv[1] if len(sys.argv)>1 else '.')
rows = [json.loads(l) for l in (p/'sorted-rows.jsonl').read_text().splitlines()]
assert [r['b'] for r in rows] == list(range(161, 10001))
assert len(rows) == 9840
cap = 10**10
is_square = lambda n: math.isqrt(n)**2 == n
# Trial division, independent of the C++ linear and progression sieves.
def kernel(n):
    d=1
    for q in range(2,math.isqrt(n)+1):
        if q*q>n: break
        e=0
        while n%q==0: n//=q; e^=1
        if e: d*=q
    return d*n
models=excluded=0
for r in rows:
    b=r['b']; d=kernel(3*(2*b+1)); assert d%2
    lo=math.isqrt((2*b+1)//d)+1
    if lo%2==0: lo+=1
    hi=math.isqrt((2*cap+1)//d)
    n=max(0,(hi-lo)//2+1)
    ex=sum(is_square(2*(b+1)*((d*t*t+1)//2)) for t in range(lo,hi+1,2))
    assert (n-ex,ex)==(r['models'],r['excluded1'])
    models+=n-ex; excluded+=ex
rich=[[r['b'],h['c'],*h['x']] for r in rows for h in r['rich']]
assert rich==json.loads((p/'rich.json').read_text())
for b,c,*xs in rich:
    observed=[x for x in range(1,100001) if is_square((x+1)*(b*x+1)*(c*x+1))]
    assert observed==xs, (b,c,observed,xs)
print(json.dumps({'rows':len(rows),'anchor_models':models,'excluded_x1':excluded,'rich_curves':len(rich),'direct_input_tests':len(rich)*100000,'rich_input_counts':dict(Counter(len(v)-2 for v in rich)),'sorted_rows_sha256':hashlib.sha256((p/'sorted-rows.jsonl').read_bytes()).hexdigest(),'rich_sha256':hashlib.sha256((p/'rich.json').read_bytes()).hexdigest(),'audit':'passed'}))
