from math import gcd
import sys
from inputs import standard,low
limit=int(sys.argv[1])
for s in range(5,limit+1,2):
    if s%3==0:continue
    L=2*s-2
    for n in range(12,2*(2*L*L*(2*L-3)+22).bit_length(),2):
        M=(1<<n)-1
        if gcd(s,M)==1 and (-s)%M not in standard(n):
            print(n,s,low(n))
