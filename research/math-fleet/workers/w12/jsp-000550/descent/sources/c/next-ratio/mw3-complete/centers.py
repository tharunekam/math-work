"""All dyadic integral product-equation disks, with centers in the same defect class."""
import sys
h=int(sys.argv[1])
live={(1,0),(1,1)}
for e in range(1,h):
    d=1<<e
    pairs=set()
    for t0,k0 in live:
        for t in (t0,t0+d):
            a,b,c=t**5-3,-5*(t**3-3),4*(t-3)
            for k in (k0,k0+d):
                if ((a*k*k+b)*k*k+c)%(2*d)==0:
                    pairs.add((t,k))
    live=pairs
m=1<<h
P=sorted({(t,(2*(t**5-3)*k*k-5*(t**3-3))%m) for t,k in live})
print('cellNext='+str([list(v) for v in P])+';')
