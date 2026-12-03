from math import comb

def choose(n,k):return comb(n,k) if 0<=k<=n else 0
def gap(g,d,u,v):
 L=2*u+v
 return (g-1)**d*g*g*choose(L,d)-g**d*sum((u if i else g-u)*(v if j else g-v)*choose(L-2*i-j,d) for i in (0,1) for j in (0,1))
