from functools import lru_cache
from math import comb
from check import f

@lru_cache(None)
def g(m):
    return f(max(1,m-6))

@lru_cache(None)
def W(x,y):
    t=g(min(x,y)); a,b=7**t,4**t
    return x*y*a//b


def main():
    N=128
    entries=split=products=steps=0
    for x in range(1,N+1):
        for y in range(1,N+1):
            w=W(x,y)
            assert w==W(y,x)
            assert x*y<=w<=comb(x+y,x)-1
            assert w<=W(x-1,y)+W(x,y-1)+1
            if min(x,y)==1: assert w==x*y
            for a in range(x+1):
                assert W(a,y)+W(x-a,y)<=w; split+=1
            for b in range(y+1):
                assert W(x,b)+W(x,y-b)<=w; split+=1
            for a in range(1,x+1):
                if x%a: continue
                for b in range(1,y+1):
                    if y%b: continue
                    assert W(a,b)*W(x//a,y//b)<=w; products+=1
            if x>=8:
                assert w+1<=2*(W(x-1,y)+1); steps+=1
            entries+=1
    count=0
    for m in range(1,257):
        for n in range(1,257):
            assert g(m)+g(n)<=g(m*n); count+=1
    print(f'PASS: {entries} entries, {split} splits, {products} lexicographic products, {steps} unit bounds, {count} exponent product inequalities')

if __name__=='__main__': main()
