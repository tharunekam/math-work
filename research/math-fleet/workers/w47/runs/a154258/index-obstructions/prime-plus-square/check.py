"""Classify every residue through modulus 987 for p plus an arbitrary Fibonacci square."""
from math import gcd

def factors(m):
    return [p for p in range(2,m+1) if m%p==0 and all(p%d for d in range(2,p))]

def orbit(m):
    a,b=0,1%m
    squares=[]
    while True:
        squares.append(a*a%m)
        a,b=b,(a+b)%m
        if (a,b)==(0,1%m):
            return squares

def classify(m):
    squares = orbit(m)
    surviving = set(range(m))
    for x in squares:
        surviving = {a for a in surviving if gcd((a-x)%m,m)>1}
        if not surviving:
            break
    values=set(squares)
    absent={a for a in surviving if all((a-p)%m not in values for p in factors(m))}
    return sorted(surviving),sorted(absent)

def main():
    expected={966:[142,427,667,855,952],987:[385]}
    for m in range(1,988):
        cover,absent=classify(m)
        assert cover==absent==expected.get(m,[]),(m,cover,absent)
    f=[0,1]
    while len(f)<=72:
        f.append(f[-1]+f[-2])
    hardest=[]
    total=0
    for m in range(1,966):
        remaining=set(range(m))
        for t in range(2,73):
            x=f[t]**2 % m
            caught={a for a in remaining if gcd((a-x)%m,m)==1}
            remaining-=caught
            total+=len(caught)
            if t==72:
                hardest.extend((m,a) for a in sorted(caught))
            if not remaining:
                break
        assert not remaining
    assert total==466095
    assert hardest==[(510,319),(570,349),(714,625),(798,121)]
    print("All 466095 residues below modulus 966 have a unit shift with index 2..72")
    for m,c in expected.items():
        print(m,"exact missing classes",c,"Fibonacci pair period",len(orbit(m)))
    print("Least odd modulus is 987; its only missing residue is 385.")

if __name__=="__main__":
    main()
