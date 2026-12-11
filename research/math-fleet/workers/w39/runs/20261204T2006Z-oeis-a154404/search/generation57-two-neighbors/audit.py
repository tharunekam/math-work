# Third independent class coverage and minimizer verification, generation 57.
# Run after all eight primary and audit shards: python3 audit.py
import hashlib,json,pathlib,re,itertools,collections,math,sympy
A=2000000000000001; Z=2019999999999999; M=7420738134810
seeds=[166783506456973,436077899932483,923076444540835]
qs=list(sympy.primerange(2,38)); assert math.prod(qs)==M
classes=set()
for n in seeds:
    terms=[(M//p)*pow(M//p,-1,p)%M for p in qs]
    for k in [0,1,2]:
        for ix in itertools.combinations(range(1,len(qs)),k):
            for vals in itertools.product(*[tuple(a for a in range(qs[i]) if a!=n%qs[i]) for i in ix]):
                classes.add((n+sum((a-n%qs[i])*terms[i] for i,a in zip(ix,vals)))%M)
classes=sorted(classes);assert len(classes)==44823
F=[]; C=[]
for s in itertools.count(2):
    v=int(sympy.fibonacci(s))
    if v>Z:break
    F.append((s,v))
for t in itertools.count(1):
    v=math.comb(2*t,t)//(t+1)
    if v>Z:break
    C.append((t,v))
H=collections.Counter(x+y for s,x in F for t,y in C if x+y+3<=Z);assert len(H)==2107
rows=[];hist=collections.Counter();mins=[];best=999;min_distinct=999;targets=0;witnesses=0;triples=0;tests=0;raw_bytes=0
for i in range(8):
    a=pathlib.Path(f'primary-{i}.tsv').read_bytes();b=pathlib.Path(f'audit-{i}.tsv').read_bytes();assert a==b
    nums=[n for c in classes[len(classes)*i//8:len(classes)*(i+1)//8] for n in range(A+(c-A)%M,Z+1,M)]
    k=0;w=0;t=0;minimum=999;shist=collections.Counter()
    for line,n in zip(a.splitlines(),nums,strict=True):
        v,d,c,*sh=map(int,line.split()); assert v==n and d==len(sh) and c==sum(H[x] for x in sh) and sh==sorted(set(sh)) and all(x<=v-3 for x in sh)
        k+=1;w+=d;t+=c;minimum=min(minimum,c);shist[c]+=1;min_distinct=min(min_distinct,d)
        if c<best:best=c;mins=[]
        if c==best:mins.append((v,sh))
    l=pathlib.Path(f'primary-{i}.log').read_text().splitlines()[0]; fields={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',l)}
    assert (k,w,t,minimum)==tuple(fields[x] for x in ('targets','witnesses','triples','min_indexed'))
    targets+=k;witnesses+=w;triples+=t;tests+=fields['tests'];raw_bytes+=len(a);hist.update(shist)
    row=dict(shard=i,targets=k,tests=fields['tests'],witnesses=w,triples=t,minimum=minimum,sha256=hashlib.sha256(a).hexdigest(),bytes=len(a),primary_seconds=float(pathlib.Path(f'primary-{i}.time').read_text().split()[1]),audit_seconds=float(pathlib.Path(f'audit-{i}.time').read_text().split()[1]));rows.append(row)
results=[]
for n,sh in mins:
    ww=[(s,t,n-x-y) for s,x in F for t,y in C if n-x-y>=3 and (n-x-y)%2 and sympy.isprime(n-x-y)]
    assert len(ww)==best and sorted(set(n-p for s,t,p in ww))==sh
    results.append({'n':str(n),'witnesses':[[s,t,str(p)] for s,t,p in ww]})
receipt=dict(interval=[str(A),str(Z)],modulus=str(M),seeds=list(map(str,seeds)),classes=len(classes),shifts=len(H),prime_wheel=1021,targets=targets,tests_per_mode=tests,distinct_prime_witness_occurrences=witnesses,indexed_triples=triples,min_indexed=best,min_distinct=min_distinct,counterexamples=hist.get(0,0),minimizers=results,histogram=dict(sorted(hist.items())),shards=rows,raw_bytes_per_mode=raw_bytes,source_sha256=hashlib.sha256(pathlib.Path('two_neighbors.cpp').read_bytes()).hexdigest(),independent_class_enumeration='Python explicit changed-coordinate combinations and CRT inverses; exact per-shard target sequence compared for all targets',independent_minimum_audit='SymPy 1.14.0 direct indexed enumeration of every global minimizer')
pathlib.Path('result.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
