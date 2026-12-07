"""Independent standard-library replay using integer Sylvester determinants."""
from fractions import Fraction
import json
from pathlib import Path

DATA=json.loads(Path(__file__).with_name("quadratic-arithmetic-certificate.json").read_text())

def trim(f):
    f=list(f)
    while f and f[-1]==0:
        f.pop()
    return f

def add(f,g):
    result=[0]*max(len(f),len(g))
    for i,value in enumerate(f):
        result[i]+=value
    for i,value in enumerate(g):
        result[i]+=value
    return trim(result)

def multiply(f,g):
    if not f or not g:
        return []
    result=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            result[i+j]+=a*b
    return trim(result)

def derivative(f):
    return trim([i*f[i] for i in range(1,len(f))])

def divide_at_one(f):
    quotient=[0]*(len(f)-1)
    quotient[-1]=f[-1]
    for i in range(len(f)-2,0,-1):
        quotient[i-1]=f[i]+quotient[i]
    assert f[0]+quotient[0]==0
    return trim(quotient)

def determinant(matrix):
    matrix=[row[:] for row in matrix]
    size=len(matrix)
    if size==0:
        return 1
    sign=1
    previous=1
    for column in range(size-1):
        if matrix[column][column]==0:
            replacement=next((row for row in range(column+1,size)
                              if matrix[row][column]),None)
            if replacement is None:
                return 0
            matrix[column],matrix[replacement]=matrix[replacement],matrix[column]
            sign=-sign
        pivot=matrix[column][column]
        for row in range(column+1,size):
            for index in range(column+1,size):
                numerator=pivot*matrix[row][index]-matrix[row][column]*matrix[column][index]
                assert numerator%previous==0
                matrix[row][index]=numerator//previous
            matrix[row][column]=0
        previous=pivot
    return sign*matrix[-1][-1]

def resultant(f,g):
    f=trim(f)
    g=trim(g)
    if not f or not g:
        return 0
    m,n=len(f)-1,len(g)-1
    if m==0:
        return f[0]**n
    if n==0:
        return g[0]**m
    size=m+n
    matrix=[]
    for coefficients,copies in ((list(reversed(f)),n),(list(reversed(g)),m)):
        for shift in range(copies):
            row=[0]*size
            row[shift:shift+len(coefficients)]=coefficients
            matrix.append(row)
    return determinant(matrix)

def discriminant(f):
    degree=len(f)-1
    value=(-1)**(degree*(degree-1)//2)*resultant(f,derivative(f))
    assert value%f[-1]==0
    return value//f[-1]

def value(coefficients,x):
    result=0
    for coefficient in coefficients:
        result=result*x+int(coefficient)
    return result

def coefficient_values(rows,h):
    return trim([value(row,h) for row in rows])

def mixed_factors(h,k,endpoint):
    U=[0,endpoint-h,h]
    X=[-1,-k,k]
    B=add(multiply(add(U,[1]),X),[1])
    C=add(multiply(multiply(U,U),X),[1])
    assert B[0]==0
    return trim(B[1:]),divide_at_one(C)

def remainder(f,g):
    f=[Fraction(x) for x in f]
    g=[Fraction(x) for x in g]
    while len(f)>=len(g):
        scale=f[-1]/g[-1]
        shift=len(f)-len(g)
        for i,coefficient in enumerate(g):
            f[i+shift]-=scale*coefficient
        f=trim(f)
    return f

def gcd(f,g):
    f=[Fraction(x) for x in f]
    g=[Fraction(x) for x in g]
    while g:
        f,g=g,remainder(f,g)
    leading=f[-1]
    return [x/leading for x in f]

def squarefree_degree(f):
    answer=0
    sign=1
    while len(f)>1:
        common=gcd(f,derivative(f))
        answer+=sign*(len(f)-len(common))
        f=common
        sign=-sign
    return answer

checks={"discriminant_grid":0,"resultant_values":0,"one_endpoint_values":0}
for endpoint in (1,-1):
    certificate=DATA["mixed"][str(endpoint)]
    P,Q=certificate["P"],certificate["Q"]
    assert len(P)<=4 and all(len(row)<=5 for row in P)
    assert len(Q)==5 and all(len(row)<=9 for row in Q)

    # disc(B3) has bidegree at most (4,4).
    for h in range(1,6):
        for k in range(1,6):
            B3,_=mixed_factors(h,k,endpoint)
            expected=k*value(list(reversed(coefficient_values(P,h))),k)
            assert discriminant(B3)==expected
            checks["discriminant_grid"]+=1

    # disc(C5) has bidegree at most (16,8).
    for h in range(1,18):
        for k in range(1,10):
            _,C5=mixed_factors(h,k,endpoint)
            expected=h**6*k*value(list(reversed(coefficient_values(Q,h))),k)
            assert discriminant(C5)==expected
            checks["discriminant_grid"]+=1

    # The resultant has h-degree at most 4*4+3*8=40.
    for h in range(2,43):
        p=coefficient_values(P,h)
        q=coefficient_values(Q,h)
        assert len(p)==(4 if endpoint==1 else 3)
        assert len(q)==5
        factor=value(DATA["p18"] if endpoint==1 else DATA["p9"],h)
        if endpoint==-1:
            factor*=(h+8)**2
        assert resultant(p,q)==-256*h**15*factor
        checks["resultant_values"]+=1

# Cnum has t-degree at most eight, so its discriminant has degree at most80.
for t in range(1,82):
    u_num=[-(t+2),-4*t*(t+1),-4*t*(t+1)**2]
    x_num=[-t*(t+2),4*(t+1)**2,-4*(t+1)**2]
    Cnum=add([t*(t+2)**3],multiply(multiply(u_num,u_num),x_num))
    expected=-2**36*t**10*(t-1)**2*(t+1)**30*(t+2)**14*(2*t+1)**2*value(DATA["p8"],t)
    assert discriminant(Cnum)==expected
    checks["one_endpoint_values"]+=1

for exponent in range(-2,5):
    for sign in (-1,1):
        assert value(DATA["p8"],sign*Fraction(2)**exponent)
for parameter in (Fraction(1),Fraction(-1,2)):
    k=-4*(parameter+1)**2/(parameter*(parameter+2))
    h=parameter*parameter*k
    j=parameter*parameter*k/(parameter+1)
    U=[-1,j,h]
    X=[-1,-k,k]
    AC=multiply(add(X,[1]),add(multiply(multiply(U,U),X),[1]))
    assert squarefree_degree(AC)==6
B3,C5=mixed_factors(-8,Fraction(-64,27),-1)
assert squarefree_degree(multiply(B3,C5))==4

for name,prime in (("p18",3),("p9",11)):
    coefficients=DATA[name]
    assert int(coefficients[0])%prime
    assert all(value(coefficients,x)%prime for x in range(prime))
assert checks=={"discriminant_grid":356,"resultant_values":82,"one_endpoint_values":81}
print("Verified independent integer determinant and interpolation certificates",checks)
