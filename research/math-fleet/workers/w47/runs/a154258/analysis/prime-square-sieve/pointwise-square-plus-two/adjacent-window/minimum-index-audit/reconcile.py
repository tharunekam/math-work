"""Check the independent C++ scan against every Python candidate, witness and divisor."""
import collections
import gzip
import hashlib
import json
import sys
from pathlib import Path

root=Path(__file__).resolve().parent
native=Path(sys.argv[1])
def artifact(suffix):
    return native.with_name(native.name+suffix)
def readgz(name):
    return json.loads(gzip.decompress((root/name).read_bytes()))
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
summary=json.loads((root/'summary.json').read_text())
exc=readgz('exception-certificates.json.gz')
deep={r['root']:r for r in readgz('deep-complete.json.gz')}
positive=readgz('positive-values.json.gz')
assert positive==sorted(set(int(line) for line in artifact('-values.txt').open()))
assert artifact('-indices.txt').read_text()==''.join((root/'index-pairs.txt').read_text().split())
expected={r['m']:r for r in exc}
assert list(expected)==summary['non_unit_roots']
byroot=collections.defaultdict(lambda:collections.defaultdict(list))
for line in artifact('-exceptions.tsv').open():
    tag,m,*values=line.split()
    byroot[int(m)][tag].append(tuple(map(int,values)))
assert set(byroot)==set(expected)
F=[0,1]
while F[-1]<=summary['range'][1]**2+2:
    F.append(F[-2]+F[-1])
all_lower_pairs=0
deep_pairs=deep_values=deep_positive_pairs=deep_composites=0
for m,row in expected.items():
    got=byroot[m];h=row['height'];n=m*m+2
    assert got['H']==[(h,)]
    assert sorted(got['W'])==sorted(map(tuple,row['witnesses']))
    lower_pairs=set()
    for i in range(2,len(F)):
        for j in range(2,len(F)):
            p=n-F[i]-F[j]**2
            if min(i,j)<h and p>=3 and p%2 and (F[i]%2 or F[j]%2):
                lower_pairs.add((i,j,p))
    assert lower_pairs=={r[:3] for r in got['D']}
    assert len(lower_pairs)==row['rejected_lower_pairs']
    assert all(1<d<p and p%d==0 for i,j,p,d in got['D'])
    assert sorted({(p,d) for i,j,p,d in got['D']})==sorted(map(tuple,row['lower_divisors']))
    all_lower_pairs+=len(lower_pairs)
    if m in deep:
        evidence=deep[m]
        positive_witnesses=set(map(tuple, evidence['prime_witnesses']))
        assert sorted(got['A'])==sorted(positive_witnesses)
        composite=dict(evidence['distinct_composite_residuals_and_smallest_prime_divisors'])
        domain={(i,j,n-F[i]-F[j]**2) for i in range(2,len(F)) for j in range(2,len(F))
                if n-F[i]-F[j]**2 >= 3 and (n-F[i]-F[j]**2)%2 and (F[i]%2 or F[j]%2)}
        assert len(domain)==evidence['legal_index_pairs']
        assert {p for i,j,p in domain}==set(composite)|{p for i,j,p in positive_witnesses}
        assert all(1<d<p and p%d==0 for p,d in composite.items())
        assert {r for r in domain if r[2] not in composite}==positive_witnesses
        deep_pairs+=len(domain)
        deep_values+=len({p for i,j,p in domain})
        deep_positive_pairs+=len(positive_witnesses)
        deep_composites+=len(composite)
counts={}
for line in (root/'native-counts.txt').read_text().splitlines():
    k,*fields=line.split()
    if k=='height':
        h,n=fields; counts.setdefault('heights',{})[h]=int(n)
    else:
        counts[k]=list(map(int,fields))
assert counts['heights']==summary['minimum_index_counts']
assert counts['roots']==[summary['root_count']]
assert counts['unit-coverage']==[summary['unit_axis_coverage'][k] for k in ('ordinary_only','squared_only','both','neither')]
assert counts['unit-hits']==[summary['unit_axis_witness_count'][k] for k in ('ordinary_unit','squared_unit')]
receipt=dict(range=summary['range'],root_count=summary['root_count'],height_counts=counts['heights'],
    unit_axis_coverage=summary['unit_axis_coverage'],unit_axis_positive_pairs=summary['unit_axis_witness_count'],
    non_unit_roots=len(exc),lower_checked_pairs=all_lower_pairs,lower_rejected_distinct_per_root=summary['rejected_lower_residuals'],
    deep_cases=summary['height_at_least_five'],all_distinct_positive_values=len(positive),
    deep_all_ordered_pairs=deep_pairs,deep_all_distinct_per_root=deep_values,
    deep_all_ordered_prime_witnesses=deep_positive_pairs,deep_all_distinct_composite_certificates=deep_composites,
    exclusive_positive_prime_division_count=counts['exhaustive-prime-divisions'][0],
    strong_compositeness_calls=counts['strong-compositeness-tests'][0],native_checked_records=counts['positive-literal-occurrences'][0],
    file_sha256={n:digest(root/n) for n in ['index-pairs.txt','summary.json','exception-certificates.json.gz','highest-cases.json.gz',
                  'positive-values.json.gz','deep-complete.json.gz','deep-receipt.json','enumerate.py','check-all.cpp','deep-certificates.py','native-counts.txt']})
(root/'verification.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
print(json.dumps(receipt,sort_keys=True))
