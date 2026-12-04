from itertools import combinations_with_replacement, product
from collections import Counter
from math import gcd
import json

def inspect(A,M,t):
    A=tuple(A)
    triples=[sum(v)%M for v in combinations_with_replacement(A,3)]
    assert len(set(triples))==len(triples)
    D={(a-b)%M for a in A for b in A}
    assert t not in D
    r4=Counter((a+b-c-d)%M for a,b,c,d in product(A,repeat=4))
    pairs=list(combinations_with_replacement(A,2))
    unordered=[]
    for p in pairs:
        for q in pairs:
            if (sum(p)-sum(q))%M==t:
                weight=(1 if p[0]==p[1] else 2)*(1 if q[0]==q[1] else 2)
                unordered.append({"positive":p,"negative":q,"weight":weight})
    assert sum(x["weight"] for x in unordered)==r4[t]
    return {"modulus":M,"A":A,"t":t,"order_of_t":M//gcd(M,t),
            "B3":True,"triple_count":len(triples),"triple_residues":sorted(triples),
            "t_outside_difference_set":True,"R4":r4[t],"integer_bound":2*len(A)-2,
            "unordered_representations":unordered}

cases=[
    inspect((0,1,5,19),30,15),
    inspect((0,10,100,301,813),1505,602),
    inspect((0,1),4,2),
]
assert cases[0]["R4"]==8
assert cases[1]["R4"]==9
assert cases[2]["R4"]==2
print(json.dumps({"scope":"exact finite modular checks, not root asymptotic proof","cases":cases},indent=2))
