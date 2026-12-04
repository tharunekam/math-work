"""Exact word and mixed-quartet tests for the (2,3,8) diameter partition."""
from collections import Counter,defaultdict
from itertools import product
from math import prod
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'matching_rigidity'))
import thirteen_multi_algebra as algebra
from thirteen_multi_algebra import graph,angular_coordinates,model
from thirteen_two_eleven import hall
from thirteen_cross_gram import options,determinant
from verify_two_two_nine import possible,signed_eight


def input_rows():
    for line in (ROOT/'two_three_eight_ranks.txt').read_text().splitlines():
        kind,payload,tag,value=line.split()
        if kind=='shape':
            J=tuple(map(int,payload.strip(',').split(',')))
            K=tuple(i for i in range(13) if int(value)>>i&1)
            assert tag=='removed' and len(K)==3
            ns=graph(J,K)[1]
            seen=set()
            sizes=[]
            for i in range(13):
                if i in seen:
                    continue
                part=[i]
                seen.add(i)
                for j in part:
                    for k in ns[j]:
                        if k not in seen:
                            seen.add(k)
                            part.append(k)
                sizes.append(len(part))
            assert sorted(sizes)==[2,3,8]
        else:
            assert kind=='word' and tag=='ranks' and len(value)==156
            b=tuple(map(int,payload))
            ranks={(i,t):tuple(map(int,value[2*(6*i+t-1):2*(6*i+t-1)+2]))
                   for i in range(13) for t in range(1,7)}
            yield J,K,b,ranks


def rank_assignments(raw,ranks,n):
    groups=defaultdict(list)
    for chord,expr in raw.items():
        groups[tuple(sorted(expr.items()))].append(chord)
    groups=list(groups.values())
    choices=[range(max(ranks[t][0] for t in group),1+min(ranks[t][1] for t in group))
             for group in groups]
    solver=algebra.unary if n==1 else algebra.test
    counts=Counter()
    for assignment in product(*choices):
        fixed=dict(ranks)
        for rank,group in zip(assignment,groups):
            for chord in group:
                fixed[chord]=(rank,rank)
        eqs=model(fixed,raw)
        if eqs is None or solver(eqs)==[]:
            counts['fixed']+=1
            continue
        seen=set(eqs)
        for count,_,_,opts in options(fixed,raw):
            if count>(16 if n==1 else 4):
                break
            row=tuple(sorted({determinant(e) for e in product(*opts)}))
            if () in row or row in seen:
                continue
            seen.add(row)
            eqs.append(row)
            if solver(eqs)==[]:
                counts['mixed']+=1
                break
        if solver(eqs)!=[]:
            counts['open']+=1
    assert sum(counts.values())==prod(map(len,choices))
    return counts


def main():
    # The original smallest angle is below pi/7; use 1/4, not the older 1/5.
    # For the second coordinate use 3/5, as in the preceding three-component proof.
    algebra.possible=possible
    algebra.factors.cache_clear()
    shapes=Counter()
    words=Counter()
    angles=Counter()
    branch_totals=Counter()
    unresolved=[]
    for J,K,b,r in input_rows():
        shapes[J,K]+=1
        ns=graph(J,K)[1]
        assert len([v for v in b if v])==7
        n=len(set(b)-{0})
        assert n in (1,2)
        angles[n]+=1
        if signed_eight(ns,b):
            words['signed eight']+=1
            continue
        raw=angular_coordinates(J,K,b)
        solver=algebra.unary if n==1 else algebra.test
        eqs=model(r,raw)
        if eqs is None or solver(eqs)==[]:
            words['fixed ranks']+=1
            continue
        if solver(eqs+hall(r,raw))==[]:
            words['rank counts']+=1
            continue
        branches=rank_assignments(raw,r,n)
        label=''.join(map(str,b))
        print('rank branches',J,K,label,sorted(branches.items()))
        branch_totals.update(branches)
        if branches['open']:
            unresolved.append((J,K,label))
        else:
            words['rank branches']+=1
    print('shapes and words',len(shapes),sum(shapes.values()))
    print('angle counts',sorted(angles.items()))
    print('word exclusions',sorted(words.items()))
    print('branch exclusions',sorted(branch_totals.items()))
    print('unresolved words',unresolved)
    assert len(shapes)==13 and sum(shapes.values())==94
    assert sum(words.values())==94 and not unresolved


if __name__=='__main__':
    main()
