"""Bytewise polynomial reduction for repeated binary Frobenius squaring in a fixed quotient."""
SQUARE_BYTES=tuple(sum(((v>>j)&1)<<(2*j) for j in range(8)).to_bytes(2,'little') for v in range(256))
def square(a):
    return int.from_bytes(b''.join(SQUARE_BYTES[v] for v in a.to_bytes((a.bit_length()+7)//8,'little')),'little')
def smallmod(a,f):
    L=f.bit_length()
    while a.bit_length()>=L:a^=f<<(a.bit_length()-L)
    return a
def red_table(f):
    degree=f.bit_length()-1;table=[0]*256
    # Combine exactly two known elimination polynomials; the top byte is triangular.
    for j in range(8):
        shift=f<<j;mask=(shift>>degree)^(1<<j)
        pivot=shift^table[mask]
        for u in range(1<<j):table[u+(1<<j)]=table[u]^pivot
    def reduce(a):
        while (k:=a.bit_length()-degree-8)>=0:
            a ^= table[a>>(degree+k)]<<k
        return a^table[a>>degree]
    return reduce
def div(a,f):
    q=0;L=f.bit_length()
    while a.bit_length()>=L:
        delta=a.bit_length()-L;q^=1<<delta;a^=f<<delta
    assert a==0
    return q
def gcd(a,b):
    while b:a,b=b,smallmod(a,b)
    return a
def ddf(f):
    deg=f.bit_length()-1;original=deg;degrees=[];i=1;y=2
    reduce=red_table(f)
    while 2*i<=deg:
        y=reduce(square(y));g=gcd(f,y^2)
        if g>1:
            v=(g.bit_length()-1)//i;assert v*i==g.bit_length()-1
            degrees.extend([i]*v);f=div(f,g);deg=f.bit_length()-1
            if f==1:break
            reduce=red_table(f);y=reduce(y)
        i+=1
    if f>1:degrees.append(deg)
    assert sum(degrees)==original
    return degrees
