from functools import cache
from math import comb

def top_ok(n, weight):
    return all(comb(n,2) >= a*3*weight-72*comb(a+1,2) for a in (1,2,3))

@cache
def best(m, x, n, used):
    if used == 96:
        return 0 if n>=9*m+1 else -10000
    if x == 0 or n+(96-used)<9*m+1:
        return -10000
    v= -10000
    for i in range(1+(96-used)//x):
        if i and not top_ok(n+i, used+i*x):
            break
        if x<m or i:
            v=max(v, i*x*x+best(m,x-1,n+i,used+i*x))
    return v

def top_hist(m,x,n,used,bound,h):
    if used == 96:
        if n>=9*m+1 and bound<=0: yield h+[0]*x
        return
    if x<=0: return
    for i in range(1+(96-used)//x):
        if i and not top_ok(n+i,used+i*x):
            break
        if (i or x<m) and i*x*x+best(m,x-1,n+i,used+i*x)>=bound:
            yield from top_hist(m,x-1,n+i,used+i*x,bound-i*x*x,h+[i])

if __name__=='__main__':
    for m in range(1,10):
        v=best(m,m,0,0)
        if v>=0:
            h=list(top_hist(m,m,0,0,v,[]))
            print(m,v,len(h),h[:4])
