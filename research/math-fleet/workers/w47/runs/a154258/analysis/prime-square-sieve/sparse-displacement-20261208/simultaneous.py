"""Independent exact integer replay of simultaneous signed-displacement lemma."""
import hashlib, json, math, pathlib, sys
sys.set_int_max_str_digits(0)
def S(X):
    fib=[0,1,1]
    while fib[-1]<=X: fib.append(fib[-1]+fib[-2])
    return {a+b*b for a in fib[2:] for b in fib[2:] if a+b*b<=X and (a%2 or b%2)}
def spf(n):
    if n%2==0:return 2
    for q in range(3,math.isqrt(n)+1,2):
        if n%q==0:return q
    return n
rows=[]
for B in [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1000000]:
    T=S(B);U=S(2*B)
    ds=sorted({h-t for h in U for t in T if abs(h-t)<=B and (h-t)%2==0})
    factors={d:spf(abs(d-1)) for d in ds if d not in (0,2)}
    P=math.lcm(2*(B+1),*factors.values());A=P-1;E=A*A-2;Q=P*E;b=Q-A
    assert 0<b<Q and b>B+E and b*b-B>max(b,P,E) and math.gcd(b,Q)==1
    assert b%P==1 and b%2==1 and (b+A)%E==0
    assert Q<P**3 and P<=2*(B+1)*math.prod(set(factors.values()))
    bsq=b*b
    for d in ds:
        q=b if d==0 else E if d==2 else factors[d]
        assert 1<q<bsq-d and (bsq-d)%q==0
        if d: assert Q%q==0
    row={'B':B,'targets':len(T),'even_targets':sum(t%2==0 for t in T),'shifts':len(U),'displacements':len(ds),'distinct_small_factors':len(set(factors.values())),'P_digits':len(str(P)),'Q_digits':len(str(Q)),'Q_sha256':hashlib.sha256(str(Q).encode()).hexdigest()}
    if B<=128:row.update(P=str(P),Q=str(Q),b=str(b),factor_pairs=[[d,q] for d,q in factors.items()])
    rows.append(row);print(B,len(T),len(ds),len(str(Q)),flush=True)
pathlib.Path(__file__).with_name('simultaneous.json').write_text(json.dumps(rows,indent=2)+'\n')
print('sum displacements',sum(x['displacements'] for x in rows),'sum targets',sum(x['targets'] for x in rows))
