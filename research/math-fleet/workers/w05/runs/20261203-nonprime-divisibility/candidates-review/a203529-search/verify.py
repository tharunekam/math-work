"""Independent exact implementation using complementary residue frequencies."""
from math import isqrt
import sys

def prime(a):
    return a>1 and all(a%d for d in range(2,isqrt(a)+1))

def run(N):
    values=[]
    m=1
    while len(values)<N:
        if not prime(m):
            values.append(m)
        m+=1
    prime_checks=power_checks=root_deficits=power_deficits=0
    minimum_power=minimum_root=N**3
    for p in range(2,N):
        if not prime(p):
            continue
        num=[0]*N
        den=[0]*N
        q=p
        while q<=2*values[-1]:
            freq=[0]*q
            pairs=0
            for j,a in enumerate(values):
                pairs+=freq[-a%q]
                freq[a%q]+=1
                # sum_{i=0}^j floor(i/q), without Legendre accumulation across n.
                k,r=divmod(j+1,q)
                required=q*k*(k-1)//2+k*r
                num[j]+=pairs
                den[j]+=required
                if required:
                    power_checks+=1
                    minimum_power=min(minimum_power,pairs-required)
                    power_deficits+=pairs<required
            q*=p
        for j in range(p,N):
            prime_checks+=1
            minimum_root=min(minimum_root,num[j]-den[j])
            if num[j]<den[j]:
                root_deficits+=1
                print('ROOT',j+1,p,num[j],den[j])
    print('N',N,'last_c',values[-1],'prime valuations',prime_checks,'prime-power counts',power_checks,
          'root deficits',root_deficits,'power deficits',power_deficits,
          'minimum root gap',minimum_root,'minimum power gap',minimum_power)

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 5000)
