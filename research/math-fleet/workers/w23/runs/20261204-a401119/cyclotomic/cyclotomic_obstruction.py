"""GF(2) arithmetic; determine from g alone whether H_g contains x,x+1 with x outside GF(4)."""
from math import gcd
from sympy import factorint, n_order
def gcd2(a,b):
    while b:
        while a and a.bit_length()>=b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a,b=b,a
    return a
def translated(g):
    z=0;j=g
    while True:
        z ^= 1<<j
        if j==0:break
        j=(j-1)&g
    return z^1
def degree(g):
    h=gcd2((1<<g)^1,translated(g));return h.bit_length()-1
if __name__=='__main__':
    mins=[]
    for g in range(3,2000,2):
        deg=degree(g)
        if deg>(2 if g%3==0 else 0) and not any(g%m==0 for m in mins):
            mins.append(g)
            print(g,deg,n_order(2,g),factorint(g))
