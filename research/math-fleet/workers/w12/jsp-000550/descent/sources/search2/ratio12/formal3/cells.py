"""Necessary reciprocal center disks at three to the precision needed in the formal Jacobian."""
import json

def get_cells(n):
    m=3**n; big=3*m
    out=set()
    qs={v*v%big for v in range(big) if v%3}
    for h in range(0,big,3):
        a,b,c=1-12*h**5,-5*(1-12*h**3),4*(1-12*h)
        for w in qs:
            if ((a*w+b)*w+c)%big==0:
                out.add((h%m,(2*a*w+b)%m))
    return sorted(out)

if __name__=="__main__":
    for n in (2,3,4):
        z=get_cells(n);print(n,len(z));open(f'cells{n}.gp','w').write('inputF='+str([list(v) for v in z])+';\n')
