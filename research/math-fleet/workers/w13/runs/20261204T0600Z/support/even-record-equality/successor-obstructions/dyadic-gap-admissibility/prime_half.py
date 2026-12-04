from math import gcd
D=45045;P=180180
for p in [3,5,7,11,13]:
    xs=[a for a in range(0,P,4) if gcd(a+1,P)==1 and (p*pow(2,a,D)+2*a)%D==0]
    print(p,xs)
