"""Integer replay of the parity density, wheel gaps, and every raw length-nine class."""
from collections import Counter
from itertools import product
from math import gcd
T=10080
rough=[n for n in range(1,211) if gcd(n,210)==1]
gaps=Counter(v-u for u,v in zip(rough,rough[1:]+[211]))
assert gaps=={2:15,4:15,6:14,8:2,10:2}
p=[1]+[0]*(T-1)
for w in range(1,10):
    for n in range(w,T):p[n]^=p[n-w]
assert sum(p)==4860
# Second period check using polynomial long division on integer bitsets.
den=1
for w in range(1,10):den^=den<<w
rem=(1<<T)|1;num=0
while rem and rem.bit_length()>=den.bit_length():
    shift=rem.bit_length()-den.bit_length();rem^=den<<shift;num|=1<<shift
assert rem==0 and num.bit_count()==sum(p)
assert all(((num>>i)&1)==v for i,v in enumerate(p))
print("wheel",sorted(gaps.items()),"target ones",sum(p),"period",T)
accepted=0;lex=[];worst=0;easy_limit=0
for word in range(256):
    a=[1,1]+[1-2*((word>>j)&1) for j in range(8)]
    inv=[1]
    for n in range(1,10):inv.append(-sum(a[j]*inv[n-j] for j in range(1,n+1)))
    weights=Counter({0:1});multiplicities={}
    for length,b in enumerate(inv,1):
        out=Counter()
        for t,k in weights.items():
            out[t+b]+=k;out[t-b]+=k
        weights=out
        if length in gaps:
            peak=max(weights.values())
            # Independent enumeration of signed dot products.
            hard=Counter(sum(x*y for x,y in zip(inv,sg)) for sg in product((-1,1),repeat=length))
            assert peak==max(hard.values());multiplicities[length]=peak
    ways=1
    for length,count in gaps.items():ways*=multiplicities[length]**count
    if ways**4<1<<435:
        accepted+=1;lex.append(word);worst=max(worst,ways)
    if a[2]==-1 and a[3]==1:
        easy_limit=max(easy_limit,ways)
        assert ways<=(1<<96) # 210-114.
print("qualifying",accepted,"out of",256)
print("largest qualifying wheel multiplicity",worst)
print("largest wheel multiplicity for raw +,-,+",easy_limit)
print("qualifying normalized raw words encoded at positions 2 through 9")
print(" ".join(map(str,lex)))
assert accepted==128 and len(lex)==len(set(lex))
assert lex==[w for w in range(256) if w%8 in (1,2,5,7)]
assert worst<1<<108 and easy_limit<1<<72
print("four-bit residues", [1,2,5,7], "certified rates on the half and the three-sign cylinder", "1/280", "7/40")
