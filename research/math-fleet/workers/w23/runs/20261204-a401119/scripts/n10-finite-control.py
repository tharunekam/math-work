import json,math
n=10; q=1<<n; M=q-1; modulus=0x409
exp=[1]; log=[-1]*q; log[1]=0
for j in range(1,M):
 x=exp[-1]<<1
 if x&q:x^=modulus
 assert 0<x<q and log[x]==-1
 log[x]=j;exp.append(x)
def power(x,d):return 0 if not x else exp[log[x]*d%M]
def orbit(d):return sorted({(d<<j)%M for j in range(n)})
def io(d):return min(orbit(d)+orbit(pow(d,-1,M)))
uni=[d for d in range(1,M) if math.gcd(d,M)==1]
reps=sorted(set(io(d) for d in uni));results={}
for d in reps:
 fib={}
 for x in range(0,q,2):
  b=power(x^1,d)^power(x,d)
  fib.setdefault(b,[]).append(x)
 delta=2*max(map(len,fib.values()))
 sample=next(([b,ff[:3]] for b,ff in fib.items() if len(ff)>=3),None)
 results[d]={'delta':delta,'sample':sample,'b1':2*len(fib.get(1,[]))}
pos=[d for d in uni if results[io(d)]['delta']==4]
assert len(pos)%n==0
print(json.dumps({'n':n,'modulus':modulus,'full_multiplicative_period':len(exp),'units':len(uni),'inverse_frobenius_classes':len(reps),'good_units':len(pos),'orbit_minima':sorted({min(orbit(d)) for d in pos}),'negative_classes_with_three_pairs':{str(d):v for d,v in results.items() if v['delta']>4},'positive_family_reps':{str(d):v for d,v in results.items() if v['delta']==4},'scope':'Independent numeric ground-field cross-check, no Lean or root receipt.'},sort_keys=True))
