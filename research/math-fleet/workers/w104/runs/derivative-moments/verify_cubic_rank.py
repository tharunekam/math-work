from collections import Counter
from itertools import combinations
from math import gcd

def test(n, polynomial):
    q = 1 << n
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & q:
                x ^= polynomial
            y >>= 1
        return z
    m = [[mul(i,j) for j in range(q)] for i in range(q)]
    def power(x, e):
        v = 1
        while e:
            if e & 1:
                v = m[v][x]
            x = m[x][x]
            e >>= 1
        return v
    for i,j,k in combinations(range(n), 3):
        d=(1<<i)+(1<<j)+(1<<k)
        d1 = [power(x^1,d)^power(x,d) for x in range(q)]
        fibres = Counter(d1)
        s2 = sum(x*x for x in fibres.values())
        s3 = sum(x**3 for x in fibres.values())
        def l(u, x):
            A,B,C=(power(x,1<<h) for h in (i,j,k))
            U,V,W=(power(u,1<<h) for h in (i,j,k))
            return m[V^W][A]^m[U^W][B]^m[U^V][C]
        columns = [[l(u,1<<h) for h in range(n)] for u in range(q)]
        constants = [d1[u]^d1[0] for u in range(q)]
        assert all(d1[x^u]^d1[x]==l(u,x)^constants[u] for u in range(q) for x in range(q))
        triples = 0
        for u in range(2,q):
            for v in range(2,q):
                if v in (u,u^1):
                    continue
                basis = {}
                def reduce(x):
                    while x and (h:=x.bit_length()-1) in basis:
                        x ^= basis[h]
                    return x
                for a,b in zip(columns[u],columns[v]):
                    col = reduce(a ^ (b<<n))
                    if col:
                        basis[col.bit_length()-1]=col
                rhs = constants[u] ^ (constants[v]<<n)
                if reduce(rhs)==0:
                    triples += 1<<(n-len(basis))
        assert triples==s3+8*q-6*s2
        assert (triples==0)==(max(fibres.values())<=4)
        assert triples%48==0
        yield (n,d,max(fibres.values()),s2,s3,triples)
if __name__=='__main__':
    print('n\td\tdelta\ts2\ts3\tordered_triples')
    for n,f in [(3,0b1011),(4,0b10011),(5,0b100101),(6,0b1000011)]:
        for row in test(n,f):
            print(*row, sep='\t')
