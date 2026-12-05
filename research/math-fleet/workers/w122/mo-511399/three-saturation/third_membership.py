"""Check new multiples for membership in the subgroup after finite-field reduction."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from sympy import primerange
import json

def coordinates(p,P):
    x,y=map(Q,P)
    if x.denominator%p==0:return None
    return (x.numerator*pow(x.denominator,-1,p)%p,y.numerator*pow(y.denominator,-1,p)%p)

def generated_mod(p,abc,points):
    a,b,c=abc;e=[-a*b%p,-a*c%p,-b*c%p]
    if len(set(e))<3:return None
    A=-sum(e);B=sum(i*j for i,j in combinations(e,2))
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;z,w=Q
        if x==z:
            if (w+y)%p==0:return None
            m=(3*x*x+2*A*x+B)*pow(2*y,-1,p)%p
        else:m=(w-y)*pow(z-x,-1,p)%p
        X=(m*m-A-x-z)%p;return X,(m*(x-X)-y)%p
    H={None}
    for g in [coordinates(p,T) for T in points]+[(r,0) for r in e]:
        if g in H:continue
        C={None};T=g
        while T not in H:
            assert T not in C;C.add(T);T=add(T,g)
        H={add(u,v) for u in H for v in C}
    return H

def main():
    basis={}
    for line in open('thirds-pending-input.txt'):
        l=list(map(int,line.split()));abc=tuple(l[:3]);D=prod(abc);basis[abc]=[(D*x,D*y) for x,y in zip(l[4::2],l[5::2])]
    groups={}
    for r in map(json.loads,open('threes-exact.jsonl')):
        abc=tuple(r['abc'])
        for X,Y in r['thirds']:groups.setdefault(abc,set()).add((Q(X),abs(Q(Y))))
    result=[]
    for abc,points in groups.items():
        todo=set(points);cert={}
        for p in primerange(5,2001):
            if not todo:break
            H=generated_mod(int(p),abc,basis[abc])
            if H is None:continue
            for Q0 in list(todo):
                im=coordinates(int(p),Q0)
                if im not in H:
                    cert[Q0]=[int(p),len(H),im];todo.remove(Q0)
        result.append(dict(abc=abc,points=[[str(x),str(y),cert.get((x,y))] for x,y in sorted(points)]))
    Path('thirds-membership.json').write_text(json.dumps(result,indent=2)+'\n')
    print('distinct range tests',sum(len(r['points']) for r in result),'proved outside',sum(bool(row[2]) for r in result for row in r['points']))
if __name__=='__main__':main()
