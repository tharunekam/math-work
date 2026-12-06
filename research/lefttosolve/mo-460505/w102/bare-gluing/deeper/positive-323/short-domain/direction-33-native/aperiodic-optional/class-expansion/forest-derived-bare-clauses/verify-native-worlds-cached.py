#!/usr/bin/env python3
"""Check the conditional native envelope by physical signed cells and exact disjuncts."""
import argparse
import base64
import hashlib
import itertools
import json
import zlib
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

N=2187
def digest(b):return hashlib.sha256(b).hexdigest()
@lru_cache(maxsize=100000)
def add(x,y):
    if x or y:return (x%3+y%3)%3+3*add(x//3,y//3)
    return 0
opp=[add(d,d) for d in range(N)]
def sub(x,y):return add(x,opp[y])
def rep(d):return min(d,opp[d])
@lru_cache(maxsize=None)
def orbit(d,t):
    if t==0:return (d,)
    points=(0,d,sub(t,d))
    assert len(set(points))==3
    return tuple(sorted(rep(sub(x,y)) for x,y in itertools.combinations(points,2)))
def value(d,t):return orbit(d,t)[0],t
def table(data):return list(zip(data[0::2],data[1::2]))
def hasset(p,d,t):
    a=d*N+t;return (p[a//8]>>(a%8))&1
def setcell(p,d,t):
    a=d*N+t;p[a//8]|=1<<(a%8)

def check(args):
    result=json.loads(args.result.read_bytes());k=result['primary']
    packet=json.loads(args.clauses.read_bytes());partition=json.loads(args.partition.read_bytes());rules=args.rules.read_bytes()
    assert digest(args.clauses.read_bytes())==result['clauses_sha256']
    assert digest(args.partition.read_bytes())==result['partition_sha256']
    assert digest(rules)==result['rules_sha256']
    dossier=args.study.parent.parent
    source=json.loads((dossier/'fixed-host-quotient.json').read_bytes());original={1:0};marks=[]
    cat=source['catalogue']
    for spec in cat['specification']:
        points=[]
        for i,r in enumerate(spec):
            x=0
            for digit in cat['rows'][r]:x=3*x+digit
            points.append(3*x+(cat['phases'][r]+(i==2))%3)
        t=add(points[0],add(points[1],points[2]));axes={rep(sub(x,y)) for x,y in itertools.combinations(points,2)}
        assert len(axes)==3
        for a in axes:assert original.setdefault(a,t)==t
        marks.append(axes|{rep(t)})
    assert len(original)==109
    clauses=[frozenset(value(d,t) for d,t in row['extra_signed_families']) for row in packet['records']]
    relevant=frozenset().union(*clauses)
    links=defaultdict(set)
    for rule in rules.decode().splitlines():
        if rule.startswith('I '):
            raw=list(map(int,rule.split()[1:]));a,b=(value(*divmod(c,N)) for c in raw);links[a].add(b)
    @lru_cache(None)
    def imply(c):
        seen={c};front=[c]
        while front:
            head=front.pop()
            for y in links.get(head,()):
                if y not in seen:seen.add(y);front.append(y)
        return frozenset(seen)&relevant
    def imposed(cells):
        return frozenset().union(*(imply(value(d,t)) for d,t in cells))
    given=imposed(list(original.items())+source['primary_tables'][0 if k==1660 else 1])
    bank=[{} for _ in range(36)];placed=[{} for _ in range(36)]
    for line in args.bank.read_text().splitlines():
        s,i,*cells=map(int,line.split());row=table(cells)
        assert len(row)==13 and i not in bank[s]
        bank[s][i]=row;placed[s][i]=imposed(row)
    roots=json.loads((args.study/'after-153'/('secondary-disjunction-'+str(k)+'-190.json')).read_bytes())
    bounds={r['original']:r for r in roots['sources']}
    cases=json.loads((dossier/('primary-'+str(k)+'-native-35.json')).read_bytes())['cases']
    fronts={r['index']:r for r in result['worlds']};collapsed={r['index']:r for r in result['failed']}
    before=[set() for _ in range(36)];after=[set() for _ in range(36)]
    eligible=next(m['unclassified'] for m in partition['primary_models'] if m['primary']==k)
    assert set(fronts)|set(collapsed)=={r[0] for r in eligible}
    assert not (set(fronts)&set(collapsed))
    rejections=0;rounds=0
    for index,native,*_ in eligible:
        frozen=bounds[index];assert frozen['native']==native
        if frozen.get('root_path'):
            raw=(args.study/frozen['root_path']).read_bytes()
            assert digest(raw)==frozen['root_sha256'];root=json.loads(raw)
            assert root['native']==[19,native] and root['original_case']==index and root['primary']==k
            domain=[bank[s].keys()&set(ids) for s,ids in enumerate(root['receipt']['remaining_all_options'])]
        else:
            domain=[set(rows) for rows in bank];domain[19]={native}
        for s,rows in enumerate(domain):before[s]|=rows
        assert len(domain)==36 and all(domain)
        names=given|imposed(cases[index]['cells'])
        while True:
            # With earlier common facts fixed, a row cannot complete any refuted conjunction.
            forbidden=[conj-names for conj in clauses]
            next_domain=[]
            valid_signatures={}
            for slot,rows in enumerate(domain):
                survive=set()
                for i in rows:
                    profile=placed[slot][i]
                    if profile not in valid_signatures:
                        valid_signatures[profile]=not any(c<=profile for c in forbidden)
                    if valid_signatures[profile]:survive.add(i)
                rejections+=len(rows)-len(survive);next_domain.append(survive)
            if not all(next_domain):
                assert index in collapsed;break
            needed=names.union(*(frozenset.intersection(*(placed[s][i] for i in ids)) for s,ids in enumerate(next_domain)))
            if names==needed:
                target=fronts[index]
                assert target['counts']==list(map(len,next_domain))
                for s,rows in enumerate(next_domain):after[s]|=rows
                break
            domain=next_domain;names=needed;rounds+=1
    lost=tuple(sorted(a-b) for a,b in zip(before,after))
    assert list(lost)==result['newly_removed_by_support']
    possible=[{cell for i in ids for cell in bank[s][i]} for s,ids in enumerate(after)]
    bits=bytearray((N*N+7)//8)
    for options in possible:
        for d,t in options:setcell(bits,d,t)
    assert bytes(bits)==zlib.decompress(base64.b64decode(result['native_possible_zlib_base64']))
    assert digest(bits)==result['native_possible_sha256']
    prior=args.prior.read_bytes();updated=bytearray(prior)
    assert digest(prior)==result['absolute_and_previous_sha256']
    for d,t,s,fresh in result['signed_representatives_with_native_witness']:
        arms=orbit(d,t);assert len(arms)==3 and d==arms[0]
        assert (set(arms)|{rep(t)})&marks[s]
        assert all((a,t) not in possible[s] for a in arms)
        assert sum(1-hasset(updated,a,t) for a in arms)==fresh
        for a in arms:setcell(updated,a,t)
    assert digest(updated)==result['updated_sha256']
    return {'primary':k,'original_worlds':len(eligible),'excluded_worlds':len(collapsed),'row_world_rejections':rejections,'extra_inference_rounds':rounds,
            'lost_union_rows':sum(map(len,lost)),'distinct_possible_signed_native_cells':sum(b.bit_count() for b in bits),'new_signed_cells':result['added_cells'],
            'confirmed_signed_mask_sha256':digest(updated),'native_bank_sha256':digest(args.bank.read_bytes())}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('study','bank','partition','clauses','prior','rules','result'):p.add_argument(name,type=Path)
    print(json.dumps(check(p.parse_args())))
