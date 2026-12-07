"""Check every small matrix and every five-set, then verify the weighted identities."""
from fractions import Fraction as F
from itertools import combinations,product
from math import comb
import json

def admitted(matrix,vertices):
    m=len(matrix)
    rows=[v for v in vertices if v<m]
    cols=[v-m for v in vertices if v>=m]
    if len(rows) in (1,3):return True
    if len(rows)!=2:return False
    return matrix[rows[0]][cols[0]]*matrix[rows[0]][cols[1]]*matrix[rows[1]][cols[0]]*matrix[rows[1]][cols[1]]<0

def audit(matrix):
    m=len(matrix);n=len(matrix[0]);v=range(m+n)
    edges={e for e in combinations(v,4) if admitted(matrix,e)}
    for s in combinations(v,5):
        assert any(f not in edges for f in combinations(s,4))
    return len(edges),comb(m+n,5)

def weighted(matrix,p,q,a):
    b=1-a
    def pair(i,j):return sum(q[s]*matrix[i][s]*matrix[j][s] for s in range(len(q)))
    U=sum(x*y*pair(i,j)**2 for i,x in enumerate(p) for j,y in enumerate(p))
    odd=F()
    for i,j in product(range(len(p)),repeat=2):
        for x,y in product(range(len(q)),repeat=2):
            if matrix[i][x]*matrix[j][x]*matrix[i][y]*matrix[j][y]==-1:
                odd+=p[i]*p[j]*q[x]*q[y]
    assert 2*odd==1-U
    prob=4*a**3*b+4*a*b**3+6*a*a*b*b*odd
    z=a*b
    assert F(11,16)-prob==(F(1,4)-z)*(F(11,4)-5*z)+3*z*z*U
    assert U>=max(sum(w*w for w in p),sum(w*w for w in q))
    assert prob<=F(11,16)-F(3,16*min(len(p),len(q)))
    return prob

def main():
    matrices=quartets=weighted_checks=0
    for m,n in [(2,2),(2,3),(3,2),(3,3)]:
        for entries in product((-1,1),repeat=m*n):
            s=[entries[i*n:(i+1)*n] for i in range(m)]
            _,q=audit(s);matrices+=1;quartets+=q
            p=[F(i+1,m*(m+1)//2) for i in range(m)]
            w=[F(n-j,n*(n+1)//2) for j in range(n)]
            for a in [F(1,3),F(1,2)]:
                weighted(s,p,w,a);weighted_checks+=1
    walsh={}
    for t in range(5):
        m=1<<t
        s=[[(-1)**((i&j).bit_count()) for j in range(m)] for i in range(m)]
        for i,j in product(range(m),repeat=2):
            assert sum(a*b for a,b in zip(s[i],s[j]))==(m if i==j else 0)
        if m<=8:
            e,k=audit(s);quartets+=k
            assert e==2*m*comb(m,3)+comb(m,2)*(m*m//4)
        val=weighted(s,[F(1,m)]*m,[F(1,m)]*m,F(1,2))
        assert val==F(11,16)-F(3,16*m)
        walsh[m]=str(val)
    print(json.dumps(dict(exhaustive_matrices=matrices,five_sets_tested=quartets,
                          weighted_small_checks=weighted_checks,Walsh_densities=walsh),indent=2))
if __name__=='__main__':main()
