from math import gcd
import json
def derivative_one(d):
    m=d
    p=0
    while True:
        p ^= 1<<m
        if m==0: break
        m=(m-1)&d
    return p^(1<<d)^1
def divrem(p,q):
    a=0
    while p and p.bit_length()>=q.bit_length():
        k=p.bit_length()-q.bit_length()
        a^=1<<k
        p^=q<<k
    return a,p
def multiplicity(p,f):
    m=0
    while p:
        u,v=divrem(p,f)
        if v:break
        m+=1
        p=u
    return m,p
accepted=[];total=0;maxd=1023
for d in range(3,maxd+1,2):
    if d%3==0:continue
    p=derivative_one(d)
    assert p.bit_length()-1==d-1
    a,p=multiplicity(p,2);b,p=multiplicity(p,3);c,p=multiplicity(p,7)
    assert a==b==1
    h=((d-1)&-(d-1)).bit_length()-1
    expected=1 if d%3==2 else 2**h+(h%2==0)
    assert c==expected, (d,c,expected)
    total+=1
    if p==1:accepted.append(d)
assert accepted==[5,7,13]
print(json.dumps({'model':'binary-polynomial long division over GF(2)','range':'3 <= odd d <= '+str(maxd)+', 3 does not divide d','tested':total,'polynomials_with_only_GF4_roots':accepted,'ordinary_multiplicity_formula_matches_all_tested':True,
'status':'finite replay; does not certify a(n) or the all-d algebraic argument'}))
