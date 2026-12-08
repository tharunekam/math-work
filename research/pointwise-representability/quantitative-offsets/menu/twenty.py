"""Exact finite certificate for twenty disjoint obstructions to Sun A308734."""
from collections import Counter
import itertools
import json

J = (0,3,4,5,6,7,9,10,12,13)
SMALL = (27,7,11,19)
LAST = 547


def factors(n):
    answer = []
    d = 2
    while d*d <= n:
        if n%d == 0:
            answer.append(d)
            while n%d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n>1:
        answer.append(n)
    return answer


def actual_shifts(row, p):
    _, a, c, b, d = row
    return [(a*pow(9,b+j,p)+c*pow(25,d,p))%p for j in J]


def banned(row, modulus):
    residues = actual_shifts(row,modulus)
    if modulus == 27:
        assert len(set(residues)) == 1
        z = residues[0]
        return {r for r in range(27) if (r-z)%3==0 and ((r-z)%9 or (r-z)%27==0)}
    return {r for r,count in Counter(residues).items() if count > 1}


def build_rows(shapes, limit=64):
    return sorted((a*9**(b+max(J)) + c*25**d,a,c,b,d)
                  for a,c in shapes for b in range(2,limit+1) for d in range(limit+1)
                  if a*9**(b+max(J)) + c*25**d <= 10**37)


def cover(shapes):
    rows=build_rows(shapes)
    masks={p:[0]*p for p in SMALL}
    last=[]
    for ix,row in enumerate(rows):
        bit=1<<ix
        for p in SMALL:
            bad=banned(row,p)
            for r in range(p):
                if r not in bad:
                    masks[p][r]|=bit
        bad=banned(row,LAST)
        assert len(bad)==4
        last.append(sum(1<<r for r in bad))
    worst=0
    witness=None
    bestCount=0
    for remainders in itertools.product(*(range(p) for p in SMALL)):
        a0,a1,a2,a3=remainders
        choices=masks[27][a0]&masks[7][a1]&masks[11][a2]&masks[19][a3]
        unanswered=(1<<LAST)-1
        while unanswered:
            assert choices
            pick=choices&-choices
            choices-=pick
            idx=pick.bit_length()-1
            before=unanswered
            unanswered &= last[idx]
        largest=rows[idx][0]
        if largest>worst:
            worst=largest
            witness=[*remainders,(before&-before).bit_length()-1]
            bestCount=0
        if largest==worst:
            bestCount+=before.bit_count()
    min_outside=min(min(a*9**(65+max(J)),c*25**65) for a,c in shapes)
    assert min_outside>worst
    return dict(shapes=shapes,moduli=[*SMALL,LAST],number_of_residue_vectors=27*7*11*19*LAST,
                worst_required_offset=str(worst),witness_remainders=witness,
                count_attaining_worst=bestCount,rows_at_worst=[r[1:] for r in rows if r[0]==worst])


def grid_547():
    p=547
    counts=Counter(pow(9,j,p) for j in J)
    repeat={r for r,n in counts.items() if n>1}
    result={}
    for h,w in [(1,2),(2,2),(1,3),(3,2),(4,1)]:
        bad=[]
        for v in range(1,p):
            unresolved=set(range(p))
            for s,t in itertools.product(range(h),range(w)):
                unresolved &= {(v*pow(25,45*t,p)+pow(9,45*s,p)*x)%p for x in repeat}
            bad.extend((v,z) for z in sorted(unresolved))
        result[f'{h}x{w}']=bad
    return result


if __name__=='__main__':
    diffs=sorted({b-a for a,b in itertools.combinations(J,2)})
    fac={k:[p for p in factors(9**k-1) if p%4==3] for k in diffs}
    assert {q for row in fac.values() for q in row}=={7,11,19,547}
    results={1:cover([(4,4)]),2:cover([(1,4),(4,1)]),3:cover([(1,1)])}
    scale=(1,4,16,64)
    primitive = {r:cover([(a,c) for a,c in itertools.product(scale,repeat=2)
                          if (r-a-c)%8 in (1,2,5)]) for r in (1,2,3,5,6,7)}
    print(json.dumps(dict(shifts=J,inert_factors=fac,grid_547=grid_547(),
                          odd_cases=results, primitive_cases=primitive),indent=2))
