"""Check the eight- and seven-residual theorems for every possible input, including CRT assignments never enumerated as integers."""
import json
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path

def odd_factors(v):
    while v%2==0:
        v//=2
    p=3
    while p*p<=v:
        if v%p==0:
            yield p
            while v%p==0:
                v//=p
        p+=2
    if v>1:
        yield v

def search(values,k):
    if k==0:
        return True
    for i,a in enumerate(values):
        if len(values)-i<k:
            return False
        if search([b for b in values[i+1:] if gcd(a,b)==1],k-1):
            return True
    return False

def universally_covered(rows,parity,shifts,k):
    labels={}
    possible={}
    masks=[]
    atom_prime=[]
    for selected in rows:
        assert len(set(selected))==len(selected)==k
        assert all(h in shifts and h%2!=parity for h in selected)
        conflicts=set()
        for a,b in combinations(selected,2):
            for p in odd_factors(abs(a-b)):
                conflicts.add((p,a%p))
        mask=0
        for atom in sorted(conflicts):
            if atom not in labels:
                bit=1<<len(labels)
                labels[atom]=bit
                atom_prime.append(atom[0])
                possible[atom[0]]=possible.get(atom[0],0)|bit
            mask|=labels[atom]
        masks.append(mask)
    nodes=0
    @lru_cache(None)
    def cover(yes,assigned):
        nonlocal nodes
        nodes+=1
        unassigned=~assigned
        best=None
        size=10**9
        for mask in masks:
            if mask&yes:
                continue
            pending=mask&unassigned
            if not pending:
                return True
            n=pending.bit_count()
            if n<size:
                best,size=pending,n
        if best is None:
            return False
        while best:
            bit=best&-best
            p=atom_prime[bit.bit_length()-1]
            if not cover(yes|bit,assigned|possible[p]):
                return False
            best-=bit
        return True
    assert cover(0,0),(parity,k)
    return nodes

def main():
    packet=json.loads(Path(__file__).with_name('seven-eight-cover.json').read_text())
    output=[]
    for k in (7,8):
        cfg=packet['k'+str(k)]
        cap=cfg['maxShift']+3
        F=[0,1]
        while F[-1]<=cap:
            F.append(F[-1]+F[-2])
        shifts={a+b*b for a in F[2:] for b in F[2:] if a+b*b<=cap and (a%2 or b%2)}
        assert max(h for rows in cfg['templates'] for r in rows for h in r)==cfg['maxShift']
        nodes=[universally_covered(rows,v,shifts,k) for v,rows in enumerate(cfg['templates'])]
        missing=[n for n in range(cap) if not search(sorted(n-h for h in shifts if n-h>=3 and (n-h)%2),k)]
        assert missing==cfg['missing'] and max(missing)==cfg['maxFail']
        output.append({'candidate_count':k,'max_shift':cap-3,'last_failure':max(missing),'all_finite_failures':missing,'proof_nodes':nodes,'tuples':[len(rows) for rows in cfg['templates']]})
    print(json.dumps(output,separators=(',',':')))

if __name__=='__main__':
    main()
