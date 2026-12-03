"""Check five-digit starts only for the 36 previously unresolved span-15 cases."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
DEP = HERE.parent / 'resume-departure'
if not DEP.is_dir():
    DEP = HERE.parent / 'coin/resume-departure'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_bytes())

def bits(n):
    return [1 << i for i in range(n.bit_length()) if (n >> i) & 1]

def change(n, b):
    return [b] * (n // b) + bits(n % b)

def trial():
    old_source = HERE / 'four-digit-check.json'
    old = load(old_source)
    span = {r['s']:r for r in old['records']}
    subjects = span[15]['survivors']
    assert len(subjects) == len(set(subjects)) == 36
    assert span[15]['tested'] == span[15]['excluded'] + len(subjects) == 16384
    b = 1 << 15
    h4_source = HERE / 'height4-tight-room.json'
    h5_source = DEP / 'height5_corridor.json'
    replay = load(HERE / 'height5-tight-independent-replay.json')
    assert replay['inputSHA256'] == digest(h5_source)
    assert old['roomSHA256'] == digest(h4_source)
    room = {3: {j:Fraction(n,1000) for j,n in enumerate(
        [483,342,252,200,166,149,141,129,122,119,117,116],start=7)},
        4:{int(j):Fraction(num) for j,num in load(h4_source)['room'].items()},
        5:{int(j):Fraction(num) for j,num in load(h5_source)['room'].items()}}
    def check_chain(u,anchor,indices):
        a = b+u
        initial = [a] if anchor=='A' else [b]
        candidate = initial[:]
        stages = []
        for i in indices:
            p = 1<<i
            h = len(candidate)
            j = 15-i
            n = sum(candidate)+p
            if p in candidate or (1<<h)*p>b or (1<<h)*p>sum(candidate):
                return
            if h>=3:
                if j not in room[h]:return
                if Fraction(2*a-n,b)<=room[h][j]:return
                stages.append([h,p,j,n,str(Fraction(2*a-n,b)),str(room[h][j])])
            candidate.append(p)
        n = sum(candidate)
        if not a<=n<2*a:return
        options = [change(n,b),[a]+change(n-a,b)]
        for other in options:
            if len(other)<=len(candidate) and sorted(other)!=sorted(candidate):
                assert sum(other)==n and all(x==a or (x<=b and x.bit_count()==1) for x in other)
                return dict(anchor=anchor,candidate=candidate,competitor=other,stages=stages)
    masks = [tuple(reversed(indices)) for indices in combinations(range(15),5)]
    def witness(u):
        for anchor in ['A','B']:
            for mask in masks:
                w=check_chain(u,anchor,mask)
                if w:return w
    examples = {u:w for u in subjects if (w:=witness(u))}
    missing = [u for u in subjects if u not in examples]
    record=dict(
        status='targeted span-15 startup certificates under existing paper corridor lemmas',
        fourDigitSHA256=digest(old_source), height4SHA256=digest(h4_source),
        height5SHA256=digest(h5_source), checkedAtSpan15=subjects,
        certificates=examples, remainingAtSpan15=missing,
        nextPreviousSpan16SurvivorAbove32768=next(u for u in span[16]['survivors'] if u>=b),
        leanChecked=False, rootSolved=False)
    (HERE/'five-digit-survivors.json').write_text(json.dumps(record,indent=2)+'\n')
    print(f'{len(examples)}/36 excluded; remaining {missing}')
    print('minimum higher span-16 unresolved in earlier four-digit table:',record['nextPreviousSpan16SurvivorAbove32768'])
if __name__=='__main__':
    trial()
