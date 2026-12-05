"""Necessary singleton and degree conditions for a minimum missing-triangle link."""
import argparse
from collections import Counter
from itertools import combinations
from math import comb


def faces(ground, size):
    return [sum(1 << v for v in face) for face in combinations(range(ground), size)]


def rank(columns):
    table = {}
    for m in columns:
        while m:
            i = m.bit_length()-1
            if i not in table: table[i] = m; break
            m ^= table[i]
    return len(table)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("links")
    parser.add_argument("maximum",type=int)
    parser.add_argument("out")
    args=parser.parse_args()
    counts=Counter()
    tri=faces(9,3)
    worst=0
    with open(args.links) as src,open(args.out,"w") as out:
        for line in src:
            E=list(map(int,line.split())); d=len(E); counts["total"]+=1
            S=[]; shared=[]
            for t in tri:
                support=sum(1<<j for j,e in enumerate(E) if e&t==e)
                if support.bit_count()==1: S.append(t)
                if support.bit_count()>=2: shared.append(support)
            left=args.maximum-d-len(S)
            if left<0: continue
            counts["capacity"]+=1
            degree=[sum((m>>i)&1 for m in E+S) for i in range(9)]
            if sum(max(0,d-u) for u in degree)>3*left or any(u+left<d for u in degree):continue
            counts["degrees"]+=1
            if rank(shared)<d:continue
            counts["binary"]+=1
            counts["raw_subsets"]+=comb(len(shared),d)
            worst=max(worst,comb(len(shared),d))
            print(*E,file=out)
    print(dict(counts),"worst_subsets",worst)
