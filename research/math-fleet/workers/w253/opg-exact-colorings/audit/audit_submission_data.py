"""Read the arrays in the submitted Lean file and independently replay every finite case."""
from collections import Counter
from hashlib import sha256
from math import prod
from pathlib import Path
import json
import re
import sys

proof_path = Path(sys.argv[1])
raw = proof_path.read_bytes()
text = raw.decode()
primes = [3, 5, 7, 11, 13, 17, 19, 23]
caps = [int(re.search(rf'def configuration{p} : SieveParameters {p} (\d+) where', text)[1])
        for p in primes]
expected_count = int(sys.argv[2]) if len(sys.argv)>2 else 3944

def tuples(name):
    match = re.search(rf'def {name} : Array \w+ := #\[(.*?)\]', text, re.S)
    return [[int(x.strip().replace('true', '1').replace('false', '0'))
             for x in row.split(',')] for row in re.findall(r'⟨(.*?)⟩', match[1])]

def attainable(shared, total, marked, selected):
    if shared:
        return [int(selected > 0)]
    return range(max(0, selected-(total-marked)), min(marked, selected)+1)

def weight(mode, count):
    return (0, int(count>0), count)[mode]

specials = {}
for c,m,a,b,r,s,qa,qb in tuples('markedCases'):
    assert a*b+r+s+1 == c and 0<a and 0<b and r<=a and s<=b
    assert (not qa or r==1) and (not qb or s==1)
    for i in range(a+1):
        for j in range(b+1):
            for u in attainable(qa,a,r,i):
                for v in attainable(qb,b,s,j):
                    assert i*j + u + v + 1 != m
    assert (c,m) not in specials
    specials[c,m] = 'parent_marked'

for c,m,a,b,ia,ta,ib,tb,between in tuples('homogeneousCases'):
    def total(i,j):
        return (1 + weight(ia, i*(i-1)//2) + weight(ta,i) +
                   weight(ib, j*(j-1)//2) + weight(tb,j) + weight(between,i*j))
    assert total(a,b) == c and all(total(i,j) != m for i in range(a+1) for j in range(b+1))
    assert (c,m) not in specials
    specials[c,m] = 'homogeneous'

claimed = re.search(r'def finiteExceptions : List \(Nat × Nat\) := \[(.*?)\]', text, re.S)[1]
expected = [(int(c),int(m)) for c,m in re.findall(r'\((\d+), (\d+)\)', claimed)]
assert len(expected) == len(set(expected)) == len(specials) == 70
assert set(specials) == set(expected)
result = {'sha256':sha256(raw).hexdigest(), 'input_bytes':len(raw), 'primes':[]}
visited=set()
used=set()
counts=Counter()
for index, (p,N) in enumerate(zip(primes,caps)):
    stride = prod(primes[:index])
    bound = 4*p*p*(N+1)
    length = 3*((bound + stride-1)//stride)
    theorem = re.search(rf"theorem small_prime_{p} : ∀ i : Fin (\d+),\s*finiteRow (\d+) (\d+) i.val", text)
    assert theorem and tuple(map(int,theorem.groups())) == (length,p,stride)
    if f"private def rows{p} " in text:
        assert re.search(rf"private def rows{p} \(i : Nat\) := finiteRow {p} {stride} i \(codes{p} i\)",text)
    assert "undefined" not in text
    array = re.search(rf'def codes{p} : Array Nat := #\[(.*?)\]', text,re.S)
    if array:
        codes = list(map(int,re.findall(r'\d+',array[1])))
        assert len(codes) == length
    else:
        encoded = int(re.search(rf'def codes{p} \(i : Nat\) : Nat := packedCode (0x[0-9a-f]+) i', text)[1],16)
        assert encoded >> (16*length) == 0
        codes = [(encoded >> (16*i)) & 65535 for i in range(length)]
    tally=Counter()
    possible=0
    for i,code in enumerate(codes):
        g,u = stride*(i//3), i%3
        c,m = 2*g+u,g+u
        if g%p == 0 or c<=10 or m<3:
            continue
        assert g<bound and m<c<=2*m<=c+2
        assert all(g%q==0 for q in primes[:index]) and (c,m) not in visited
        visited.add((c,m))
        possible += 1
        if code:
            a,d = code%128, code//128
            b, left = divmod(c-1-d,a)
            assert left==0 and a>=2
            L = b//3 if (b//3)%2 else b//3-1
            e = b-3*L
            assert L>0 and L%2==1 and 0<=e<=5 and d<=L
            assert c==a*(3*L+e)+d+1 and b+d+1<m and a*(L+e)+d+1<m
            assert all((m-1-d)%j != 0 for j in range(2,a+1))
            method = 'least_prime_triangles' if a==p else 'alternate_triangles'
        else:
            assert (c,m) in specials
            used.add((c,m))
            method=specials[c,m]
        tally[method]+=1
        counts[method]+=1
    result['primes'].append({'p':p, 'stride':stride, 'N':N,'cutoff_exclusive':bound,
        'encoded_rows':len(codes),'valid_cases':possible,'methods':dict(sorted(tally.items()))})
assert visited and used==set(specials)
assert len(visited)==expected_count and sum(counts.values())==expected_count
result['totals'] = dict(sorted(counts.items()))
result['distinct_cases'] = len(visited)
result['exception_pairs_seen'] = len(used)
print(json.dumps(result,indent=2))
