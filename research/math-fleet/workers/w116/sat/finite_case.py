"""Generate clauses forced by the exact 16-point Erdős 107 sign case."""
from argparse import ArgumentParser
from case_spec import CaseSpec
from itertools import combinations
from math import comb
from pathlib import Path
import json

def variable(t):
    a,b,c=t
    return 1+comb(c,3)+comb(b,2)+a

def chains(points):
    return [variable(points[i:i+3]) for i in range(len(points)-2)]

def generate(case):
    points=range(16)
    for anchor in case.anchors:
        sign = 1 if anchor.sign else -1
        yield 'anchor', anchor.points, [sign * variable(anchor.points)]
    for t in combinations(points,4):
        variables=list(map(variable,combinations(t,3)))
        for i,j,k in combinations(variables,3):
            yield 'packet',t,[-i,j,-k]
            yield 'packet',t,[i,-j,k]
    for n,key,sign in [(5,'mono5',-1),(6,'mono6',1)]:
        for t in combinations(points,n):
            yield key,t,[sign*v for v in chains(t)]
    for a,b in combinations(points,2):
        interior=range(a+1,b)
        for c,d in combinations(interior,2):
            positive=chains((a,c,d,b))
            for e,f in combinations(interior,2):
                negative=chains((a,e,f,b))
                if set(positive).isdisjoint(negative):
                    yield 'join44',(a,b,c,d,e,f),[-x for x in positive]+negative
        for x in interior:
            positive=variable((a,x,b))
            for d,e,f in combinations(interior,3):
                negative=chains((a,d,e,f,b))
                yield 'join53',(a,b,x,d,e,f),[-positive]+negative

def main():
    parser=ArgumentParser()
    parser.add_argument('--case', type=Path, required=True)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    rows=list(generate(CaseSpec.load(args.case)))
    with (args.out/'input.cnf').open('w') as out:
        print('p cnf',560,len(rows),file=out)
        for _,__,lits in rows:
            print(*lits,0,file=out)
    with (args.out/'clauses.jsonl').open('w') as out:
        for cid,(kind,t,lits) in enumerate(rows,1):
            print(json.dumps(dict(id=cid,kind=kind,points=t,lits=lits),separators=(',',':')),file=out)

if __name__=='__main__':
    main()
