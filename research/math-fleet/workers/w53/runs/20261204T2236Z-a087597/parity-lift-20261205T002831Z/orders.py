from math import prod
for p,factors in [(3,{2:1}),(487,{2:1,3:5}),(56598313,{2:3,3:1,31:1,127:1,599:1})]:
    assert prod(r**e for r,e in factors.items())==p-1
    print('p',p,'factorization of p-1',factors)
    o=p-1
    for r in factors:
        while o%r==0 and pow(10,o//r,p)==1: o//=r
    print('order',o,'power mod p',pow(10,o,p))
    for r in factors:
        if o%r==0: print('proper-order test',r,pow(10,o//r,p))
    v=1
    while pow(10,o,p**(v+1))==1: v+=1
    print('valuation',v,'power mod p^(v+1)',pow(10,o,p**(v+1)))
