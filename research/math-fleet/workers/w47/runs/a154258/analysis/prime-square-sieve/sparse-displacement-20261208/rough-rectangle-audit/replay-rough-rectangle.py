"""Exact sieves on deterministic original inputs in the four independently certified root shells."""
import hashlib,json,math,random,subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parent
source=next((root/'git').rglob('proth-simultaneous.json'))
cuts=[31,257,1009,4093,16381,65521]
cases=json.loads(source.read_bytes())
lines=[str(len(cases))];fixtures=[];checks={};primes=[]
for v in range(2,258):
    if all(v%p for p in primes if p*p<=v):primes.append(v)
small_primorial=math.prod(primes)
for row in cases:
    m=int(row['m']);K=math.log(m-1)/math.log((1+math.sqrt(5))/2)
    s0,s1=math.ceil(K/6),math.floor(K/3)
    t0,t1=math.ceil(K/3),math.floor(5*K/12)
    fib=[0,1]
    while fib[-1]<=2*m:fib.append(sum(fib[-2:]))
    vals=[(fib[s]+fib[t]**2,s,t) for s in range(s0,s1+1) for t in range(t0,t1+1)]
    assert len(vals)==len({a for a,s,t in vals}) and all(2<=a<=2*m for a,s,t in vals)
    location={a:k for k,(a,s,t) in enumerate(vals)}
    rng=random.Random(20261208+row['B']);targets=[];seen=set()
    while len(targets)<128:
        i=rng.randrange(2,len(fib));j=rng.randrange(2,(len(fib)+2)//2)
        u=fib[i]+fib[j]**2
        if u>2*m or u in seen or not(fib[i]%2 or fib[j]%2):continue
        targets.append((i,j,location.get(u,-1)));seen.add(u)
        if len(targets)<=4:
            n=m*m+u
            checks[row['B'],i,j]=sum(
                a!=u and (fib[s]%2 or fib[t]%2) and math.gcd(n-a,small_primorial)==1
                for a,s,t in vals)
    fixtures.append({'B':row['B'],'root':str(m),'s':[s0,s1],'t':[t0,t1],
                     'competing_box_pairs':len(vals),'distinct_given_offsets':len(seen)})
    lines.append(' '.join(map(str,[row['B'],m,s0,s1,t0,t1,len(targets)])))
    lines.extend(' '.join(map(str,x)) for x in targets)
binary=root/'check-rough-rectangle'
p=subprocess.run([str(binary)],input=('\n'.join(lines)+'\n').encode(),capture_output=True,check=True)
assert not p.stderr
records=[list(map(int,line.split())) for line in p.stdout.splitlines()]
assert len(records)==512 and len({tuple(r[:3]) for r in records})==512
for b,i,j,*counts in records:
    assert all(x>=y>=0 for x,y in zip(counts,counts[1:]))
    if (b,i,j) in checks:assert checks[b,i,j]==counts[1]
for row in fixtures:
    hits=[r[3:] for r in records if r[0]==row['B']]
    row['minimum_rough_candidates']=[min(v[k] for v in hits) for k in range(len(cuts))]
    row['maximum_rough_candidates']=[max(v[k] for v in hits) for k in range(len(cuts))]
out=root/'out'
(out/'rough-rectangle-counts.tsv').write_bytes(p.stdout)
receipt=dict(cutoffs=cuts,fixtures=fixtures,all_rows=len(records),independent_direct_gcd_samples=len(checks),
            counts_sha256=hashlib.sha256(p.stdout).hexdigest(),source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
            cpp_sha256=hashlib.sha256((root/'check-rough-rectangle.cpp').read_bytes()).hexdigest(),checker='g++ -std=c++17 -O3 check-rough-rectangle.cpp -o check-rough-rectangle; python replay-rough-rectangle.py',exit=0)
(out/'rough-rectangle-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps([(r['B'],r['minimum_rough_candidates']) for r in fixtures]),flush=True)
