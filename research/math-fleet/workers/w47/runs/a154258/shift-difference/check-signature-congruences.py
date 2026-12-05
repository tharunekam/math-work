"""Verify the finite signed identities used in SIGNATURE-CONGRUENCES.md."""
from functools import cache

@cache
def f(n):
    if n < 0:
        return (-1 if n%2==0 else 1)*f(-n)
    if n < 2:
        return n
    return f(n-1)+f(n-2)

rows = [["11","11",48,[-4,1,8,5]],["11","10",17,[-2,1,-7,3]],["11","01",35,[-4,1,6,5]],["10","11",27,[-1,0,4,5]],["10","10",14,[-2,0,-7,0]],["10","01",14,[-4,0,-3,4]],["01","11",33,[-6,1,-1,5]],["01","10",12,[-6,1,-1,3]],["odd shift","odd shift",46,[-6,5,-2,6]]]
for first,second,d,(s,t,b,u) in rows:
    assert f(s)+f(t)**2+d==f(b)+f(u)**2
    a,c = (f(s)%2,f(t)%2),(f(b)%2,f(u)%2)
    if first=="odd shift":
        assert sum(a)%2==sum(c)%2==1
    else:
        assert a==tuple(map(int,first)) and c==tuple(map(int,second))
a,b=0,1
even=set()
for i in range(12):
    if a%2==0: even.add(a)
    a,b=b,(a+b)%8
assert (a,b)==(0,1) and even=={0,2}
assert all((q*q)%8==1 for q in (1,3,5,7))
print(f"{len(rows)} signed identities and the exact modulo-eight obstruction verified")
