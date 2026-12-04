"""Signed specializations of the homogeneous integral-center equation at thickness-one nodes."""
D=(1296,192,0,-600,0,192,9)
def ev(poly,x):
    return sum(a*x**i for i,a in enumerate(poly))
def getcells(p):
    r={71:28,401:108}[p]
    squares={j*j%p for j in range(p)}
    cells=set()
    for rev in [0,1]:
        for h in ([0] if rev else range(p)):
            u,v=(h,1) if rev else (1,h)
            a,b,c=(v**5-12*u**5)%p,-5*(v**3-12*u**3)%p,4*(v-12*u)%p
            for w in squares:
                if ((a*w+b)*w+c)%p:continue
                z=(2*a*w+b)%p
                if not rev and h==r:
                    assert z==0 and ev(D,r)%(p*p)!=0
                    continue
                cells.add((rev,1,h,z))
    return sorted(cells)
if __name__=='__main__':
    for p in [71,401]:
        cells=getcells(p)
        print(p,len(cells))
        open(f'cells{p}.gp','w').write('listOdd='+str([list(c) for c in cells])+';\n')
