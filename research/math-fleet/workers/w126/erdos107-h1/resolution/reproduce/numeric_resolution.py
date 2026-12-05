TAUT = (1,1)

def encode(row):
    p=n=0
    for x in row:
        if x%2: p |= 1<<(x//2)
        else: n |= 1<<(x//2)
    return p,n

def resolve(a,b):
    p=a[0]&b[1]
    if not p: a,b=b,a;p=a[0]&b[1]
    bit=1<<max(0,p.bit_length()-1)
    return (a[0]^bit)|b[0], a[1]|(b[1]^bit)

