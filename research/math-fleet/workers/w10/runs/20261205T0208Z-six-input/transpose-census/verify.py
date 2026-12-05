"""Reconcile every normalized model, inherited column, entire second frontier, and local congruence filter."""
from collections import Counter
from itertools import combinations
from math import gcd,isqrt,prod
from transposition import D,base,paths,read_sources
import hashlib,json
import refine
def read(name):return list(map(json.loads,(D/name).read_bytes().splitlines()))
def key(r):return tuple(r['abc'])
def mark(r):return set(x for x,_ in r['marks'])
src=read('first-generation.jsonl');raw=read('first-pell.jsonl');extra=read('refined-pell.jsonl')
source={key(r):r for r in src};first={key(r):r for r in raw};repl={key(r):r for r in extra}
assert len(src)==len(source)==len(raw)==len(first)
assert set(source)==set(first) and {a for a,r in first.items() if r['status']=='budget_skipped'}==set(repl)
first.update(repl);second={key(r):r for r in read('round-2-pell.jsonl')};secondSrc={key(r):r for r in read('round-2-input.jsonl')}
assert not first.keys()&second.keys() and second.keys()==secondSrc.keys()
def outgoing(rows):
    result=set();trials=0
    for r in rows.values():
        for triple in combinations(sorted(mark(r)),3):
            g=gcd(*triple);result.add(tuple(x//g for x in triple));trials+=1
    return result,trials
nexts,trials=outgoing(first);after,trials2=outgoing(second)
assert nexts-first.keys()==second.keys() and after<=first.keys()|second.keys()
assert all(r['status'] in ['completed','inherited'] and int(r['bound'])==10**100 for r in [*first.values(),*second.values()])
for a,r in (first|second).items():
    p=source[a] if a in first else secondSrc[a]
    assert set(p['inherited'])<=mark(r)
    assert all(t>0 and y>0 and prod(1+v*t for v in a)==y*y for t,y in r['marks'])
def hist(z):return dict(sorted(Counter(len(mark(r)) for r in z.values()).items()))
prior=json.load(open(base/'chebyshev/prior-models.json'))
cmp210={tuple(r['abc']):r['x'] for r in prior['models']}
five=[dict(r,prior210=cmp210.get(a)) for a,r in sorted((first|second).items()) if len(mark(r))>=5]
small=list(combinations(range(1,10),3))[::2]+[tuple(r['abc']) for r in extra]
refine.BOUND=550;nmarks=0
for a in small:
    want=[x for x in range(1,551) if isqrt(prod(1+t*x for t in a))**2==prod(1+t*x for t in a)]
    got=refine.solve(a);assert sorted(mark(got))==want
    nmarks+=len(want)
total=first|second
summary=dict(ceiling=str(10**100),sourceSHA256={p:hashlib.sha256((base/p).read_bytes()).hexdigest() for p in paths},firstTargets=len(first),firstHistogram=hist(first),secondRawTriples=trials,secondDistinct=len(second),secondHistogram=hist(second),thirdRawTriples=trials2,thirdNew=0,distinctTotal=len(total),combinedHistogram=hist(total),priorExactlyReused=sum(r['status']=='inherited' for r in total.values()),newlyProjectedOrExtended=sum(r['status']=='completed' for r in total.values()),filteredResiduals=len(extra),residualCFStreams=sum(r['estimatedStreams'] for r in extra),residualNormRecords=sum(r['norms'] for r in extra),five=five,regressionCases=len(small),regressionCutoff=550,regressionDirectPositiveMarks=nmarks)
print(json.dumps(summary,separators=(',',':')))
