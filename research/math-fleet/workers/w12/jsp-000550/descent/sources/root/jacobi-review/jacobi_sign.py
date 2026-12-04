"""Exact sign of an automorphism of a finite abelian group of odd order.

The invariant factors are ascending and the matrix acts on columns.
No integer factorization or third-party package is used.
"""
from math import gcd

def determinant(matrix):
    """Integer Bareiss elimination, with exact-division checks."""
    a=[list(row) for row in matrix];n=len(a)
    if any(len(row)!=n for row in a):raise ValueError('nonsquare matrix')
    if n==0:return 1
    if n==1:return a[0][0]
    sign=1;previous=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if a[i][k]),None)
        if pivot is None:return 0
        if pivot!=k:a[k],a[pivot]=a[pivot],a[k];sign=-sign
        value=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,r=divmod(a[i][j]*value-a[i][k]*a[k][j],previous)
                if r:raise ArithmeticError('nonexact Bareiss division')
                a[i][j]=q
            a[i][k]=0
        previous=value
    return sign*a[-1][-1]

def jacobi(a,n):
    """Binary Jacobi symbol, including denominator one."""
    if n<=0 or n%2==0:raise ValueError('positive odd denominator required')
    a%=n;result=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):result=-result
        a,n=n,a
        if a%4==n%4==3:result=-result
        a%=n
    return result if n==1 else 0

def automorphism_sign(invariants,matrix,with_receipt=False):
    """Return sign; reject a nonendomorphism or a nonautomorphism.

    Matrix row i is read modulo invariants[i]. Arbitrary integer lifts
    give the same sign. Trivial factors d_i=1 are permitted.
    """
    d=list(invariants);a=[list(row) for row in matrix];n=len(d)
    if len(a)!=n or any(len(row)!=n for row in a):raise ValueError('shape')
    if any(v<=0 or v%2==0 for v in d):raise ValueError('positive odd invariant factors')
    if any(d[i]%d[i-1] for i in range(1,n)):raise ValueError('invariants must divide successors')
    if any(a[i][j]*d[j]%d[i] for i in range(n) for j in range(n)):
        raise ValueError('matrix is not an endomorphism')
    result=1;previous=1;rows=[]
    for i,value in enumerate(d):
        quotient=value//previous
        minor=determinant([row[i:] for row in a[i:]])
        if gcd(minor,quotient)!=1:raise ValueError('matrix is not an automorphism')
        bit=jacobi(minor,quotient);assert bit in (-1,1)
        result*=bit;rows.append(dict(index=i,quotient=quotient,minor=minor,jacobi=bit))
        previous=value
    return (result,rows) if with_receipt else result

def permutation_sign(permutation):
    """Independent definition: sign=(-1)^(size-number of cycles)."""
    p=list(permutation);n=len(p)
    if sorted(p)!=list(range(n)):raise ValueError('not a permutation')
    seen=[False]*n;cycles=0
    for start in range(n):
        if not seen[start]:
            cycles+=1;j=start
            while not seen[j]:seen[j]=True;j=p[j]
    return -1 if (n-cycles)%2 else 1
