"""Read the bounded search receipts and independently verify near-minimum counts."""
import hashlib
import json
from pathlib import Path
from sympy import isprime

def shifts(n):
    values=[]
    a,b=1,2
    while a<=n-3:
        if a%2:
            values.append(a)
        a,b=b,a+b
    return {u+v*v for u in values for v in values if u+v*v<=n-3}

bases=[30_000_001,1_000_000_001,100_000_000_000_001]
certs=[]
for n,p,k in zip(bases,[71,97,101],[1,2,3]):
    s=shifts(n)
    generated=set(map(int,Path(f'shifts-{n}.txt').read_text().splitlines()))
    assert generated==s
    entry=json.loads(Path(f'certified-{n}-{p}-{k}.json').read_text())
    assert entry['complete'] and entry['base_residues_certified']==255255
    assert (entry['max_prime'],entry['survivors_guaranteed'])==(p,k)
    certs.append(dict(n=n,shifts=len(s),largest_shift=max(s),**entry))
ranges=[('low',1_000_000_001,3_000_000_000),('lowplus',3_000_000_001,100_000_000_000),('mid',100_000_000_001,300_000_000_000),('midplus',300_000_000_001,10_000_000_000_000),('high',100_000_000_000_001,300_000_000_000_000)]
runs=[]
near=[]
for label,lo,hi in ranges:
    out=json.loads(Path(label+'-cap10.txt').read_text())
    with Path(label+'.txt').open() as f:
        m,k=map(int,next(f).split())
        residues=[int(line.split(maxsplit=1)[0]) for line in f]
    assert len(residues)==len(set(residues))==k
    visits=sum((hi-r)//m-(lo-1-r)//m for r in residues)
    assert visits==out['checked']==sum(out['hist'])
    assert out['zero_screen_hits']==0
    if sum(out['hist'][:7]):
        lines=Path(label+'-below7.txt').read_text().splitlines()
        assert len(lines)==sum(out['hist'][:7])
        for line in lines:
            n,h=map(int,line.split())
            primes=sorted(n-s for s in shifts(n) if isprime(n-s))
            assert len(primes)>=h and lo<=n<=hi and n%m in residues
            near.append(dict(n=n,screen_hits=h,distinct_primes=len(primes),first_primes=primes[:7]))
    runs.append(dict(label=label,lo=lo,hi=hi,modulus=m,congruence_classes=k,**out))
n=2_055_831_561
pairs=shifts(n)
primes=sorted(n-s for s in pairs if isprime(n-s))
assert len(primes)==7 and all(v['distinct_primes']>=7 for v in near)
result=dict(formal_target='oeis-a154258',scope='odd integers in selected congruence classes',sources=['cover.cpp','barrier.cpp','wheel.py','search.cpp','verify.py'],uniform_coprime_bounds=certs,ranges=runs,total_checked=sum(x['checked'] for x in runs),minimum_distinct_primes_on_searched_set=7,attaining_n=n,attaining_prime_residuals=primes,corrected_low_screens=near,all_n_proof=False,disproof=False)
Path('evidence.json').write_text(json.dumps(result,indent=2)+'\n')
print(result['total_checked'],len(near),primes)
