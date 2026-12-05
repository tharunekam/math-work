from itertools import product
from math import gcd
import json
import sympy as sy


# Elements of F_q are encoded with the least significant base-p digit
# as their constant coefficient in the lexicographically first monic
# irreducible polynomial found below. Members of F_(q^2) are pairs (a,b)
# representing a+b*x modulo x^2-t*x+n.


def verify(q):
    (p,k), = sy.factorint(q).items()
    z=sy.symbols("z")
    def ds(a):
        return [(a//p**i)%p for i in range(k)]
    vals=[ds(a) for a in range(q)]
    def enc(A):
        return sum((v%p)*p**i for i,v in enumerate(A))
    if k>1:
        for coeff in product(range(p),repeat=k):
            if coeff[0] and sy.Poly(z**k+sum(v*z**i for i,v in enumerate(coeff)),z,modulus=p).is_irreducible:break
    else: coeff=(0,)
    def mult(a,b):
        s=[0]*(2*k-1)
        for i,v in enumerate(vals[a]):
            for j,w in enumerate(vals[b]): s[i+j]+=v*w
        for i in range(2*k-2,k-1,-1):
            for j,v in enumerate(coeff):s[i-k+j]-=v*s[i]
        return enc(s[:k])
    add=[[enc([v+w for v,w in zip(A,B)]) for B in vals] for A in vals]
    mul=[[mult(a,b) for b in range(q)] for a in range(q)]
    neg=[enc([-v for v in A]) for A in vals]
    def sub(a,b):return add[a][neg[b]]
    M=q*q-1
    def rootpowers(t,n):
        X=(0,1); aa=[]
        while True:
            aa.append(X)
            a,b=X
            X=(neg[mul[n][b]],add[a][mul[t][b]])
            if X==(0,1):return aa
            if len(aa)>=M:return []
    powers = None
    for t in range(1,q):
        for n in range(1,q):
            pw = rootpowers(t,n)
            if len(pw) == M:
                powers = [pw[-1]] + pw[:-1]
                trace = t
                break
        if powers is not None: break
    logs = {point:i for i,point in enumerate(powers)}
    zero = (0,0)
    one = (1,0)
    def plus(z,h):
        return (add[z[0]][h[0]], add[z[1]][h[1]])
    def minus(z,h):
        return (sub(z[0],h[0]), sub(z[1],h[1]))
    def times(z,h):
        if z==zero or h==zero: return zero
        return powers[(logs[z]+logs[h])%M]
    def inv(z):
        return powers[-logs[z]%M]

    Q, L = q+1, 2*q
    certified = blocked = count = 0
    for u in range(1,M):
        if gcd(u,M)!=1:continue
        def X(j): return powers[u*j%M]
        def W(j): return X((q-1)*j)
        a, b = W(-2), W(-1)
        A, B = X(-(Q-2)), X(-(Q-1))
        delta = inv(minus(a,b))
        paired = plus(one,X(-Q))
        subtotal = times(plus(one,one),times(times(A,B),times(delta,delta)))
        for j in range(Q-2):
            radius=W(j)
            left=inv(minus(radius,a))
            right=inv(minus(radius,b))
            doubled=times(X(-2*j-Q),times(left,right))
            single=times(times(paired,X(-j)),times(delta,minus(times(B,right),times(A,left))))
            subtotal=plus(subtotal,plus(doubled,single))
        moment=plus(one,times(X(L*(L-1)//2),subtotal))
        assert moment[1] == 0
        values = [sub(1,add[add[a][a]][mul[trace][b]]) for i in range(M) for a,b in [X(i)]]
        cycle = values+values
        total = good = 0
        for i in range(M):
            product_value = 1
            for value in cycle[i:i+L]:
                product_value = mul[product_value][value]
            total = add[total][product_value]
            good += product_value!=0
        # The cardinality of E* is q²−1 = −1 in F.
        assert neg[total] == moment[0]
        count += 1
        certified += moment != zero
        blocked += good == 0
    return dict(q=q, generators=count, certified_by_nonzero_moment=certified,
                covers_every_phase=blocked)

print(json.dumps([verify(q) for q in (4,5,7,8,9,11,13,16,17,19,23,25,27,29,31)]))
