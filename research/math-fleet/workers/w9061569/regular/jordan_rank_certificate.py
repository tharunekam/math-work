"""Standalone exact GF(2) certificate. Requires only Python 3."""
def rank(rows):
    pivots={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i not in pivots:
                pivots[i]=x
                break
            x^=pivots[i]
    return len(pivots)

def multiply(R,S):
    out=[]
    for x in R:
        y=0
        while x:
            bit=x&-x
            y^=S[bit.bit_length()-1]
            x^=bit
        out.append(y)
    return out

def verify():
    n=44;k=4;q=11
    C=[[int((i%q+j%q-(i//q)*(j//q))%q==0) for j in range(n)] for i in range(n)]
    for i,j in [(2,20),(27,34)]:
        assert C[i][j]==1 and C[i][i]==C[j][j]==0
        C[i][j]=C[j][i]=0;C[i][i]=C[j][j]=1
    assert all(sum(row)==4 for row in C)
    assert sum(C[i][i] for i in range(n))==8
    B=[[sum(C[i][t]*C[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
    assert all(B[i][i]==4 and all(B[i][j] in (0,1) for j in range(n) if j!=i) for i in range(n))
    L=[[int(i!=j)*(1-B[i][j]) for j in range(n)] for i in range(n)]
    assert all(sum(row)==31 for row in L)
    M=[sum(((B[i][j]+int(i==j))%2)<<j for j in range(n)) for i in range(n)]
    P=[1<<i for i in range(n)];r=[]
    for j in range(12):
        r.append(rank(P));P=multiply(P,M)
    assert r==[44,42,40,38,36,34,32,30,28,26,24,24]
    return r

if __name__=="__main__":
    print(verify())
