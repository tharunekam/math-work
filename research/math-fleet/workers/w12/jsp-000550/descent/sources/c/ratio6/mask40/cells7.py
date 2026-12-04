"""Project all primitive directions and common scale residues to the odd integral model."""
D=[324,96,0,-300,0,96,9]
def ev(c,t):return sum(v*t**i for i,v in enumerate(c))
def getcells(p):
    M=p*p;node=-1
    out=set();squares={k*k%M for k in range(M)}
    for rev in (0,1):
        for t in range(0,M,p if rev else 1):
            u,v=(t,1) if rev else (1,t)
            for w in squares:
                a,b,c=v**5-6*u**5,-5*(v**3-6*u**3),4*(v-6*u)
                if ((a*w+b)*w+c)%M:continue
                z=(2*a*w+b)%M
                if rev or (t-node)%p:
                    out.add((rev,1,t%p,z%p))
                elif (ev(D,t)-z*z)%(p**3)==0:
                    out.add((0,2,t,z))
    return sorted(out)
