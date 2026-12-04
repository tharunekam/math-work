"""Independent nonagon enumeration in a different basis and root embedding."""

from itertools import combinations, product

P=1009
assert all(P % j != 0 for j in range(2,32))
W=pow(337,2,P)
assert W != 337 and pow(W,9,P)==1 and pow(W,3,P)!=1
DELTA=next(a for a in range(12,100) if pow(a,(P-1)//2,P)==P-1)
T=[2,(W+pow(W,-1,P))%P]
for j in range(2,9):
    T.append((T[1]*T[-1]-T[-2])%P)
assert len(set(T))==5
OLD={((2-t)%P,0) for t in T[1:5]}


def spoke(r,t):
    a,b=r
    return ((1+a*a+DELTA*b*b-t*a)%P, ((2*a-t)*b)%P)


def sep(site,other):
    q,(a,b)=site
    l,(c,d)=other
    t=T[(q-l)%9]
    # Split x and sqrt(DELTA) parts of r^2+s^2-r*s*T_{q-l}.
    return ((a*a+c*c+DELTA*(b*b+d*d)-t*(a*c+DELTA*b*d))%P,
            (2*(a*b+c*d)-t*(b*c+a*d))%P)


def main():
    # A spoke in the base field forces b=0 or 2a equal to its trace.
    candidates={(x,0) for x in range(P)}
    for t in set(T):
        candidates.update(((t*pow(2,-1,P))%P,y) for y in range(1,P))
    fresh={}
    for r in candidates-{(0,0),(1,0)}:
        spokes={spoke(r,t) for t in set(T)}
        if spokes & {(c,0) for c,_ in OLD if c!=(2-T[4])%P} and len(spokes-OLD)<=4:
            fresh[r]=spokes-OLD
    sites=[(q,r) for q,r in product(range(1,9),sorted(fresh))]
    nbr={i:set() for i in range(len(sites))}
    fd={}
    for i,j in combinations(nbr,2):
        if sites[i][0]==sites[j][0]:
            continue
        combined=fresh[sites[i][1]]|fresh[sites[j][1]]|({sep(sites[i],sites[j])}-OLD)
        if len(combined)<=4:
            fd[i,j]=combined
            nbr[i].add(j)
            nbr[j].add(i)
    triples={}
    for (i,j),p in fd.items():
        for k in sorted(nbr[i]&nbr[j]):
            if k<=j: continue
            p3=p|fd[i,k]|fd[j,k]
            if len(p3)<=4:
                assert len(p3)==4
                triples[i,j,k]=p3|OLD
    quartets=0
    for (i,j,k),p3 in triples.items():
        for l in nbr[i]&nbr[j]&nbr[k]:
            if l>k and len(p3|fd[i,l]|fd[j,l]|fd[k,l])<=8:
                quartets+=1
    assert quartets==0
    # Exhaust every possible special radius, first selecting its first spoke
    # in any eligible palette. This does not divide by a trace difference.
    first_values=set.union(*triples.values())
    specials=[(a,b) for a,b in product(range(P),repeat=2)
              if spoke((a,b),T[1]) in first_values]
    for inds,pal in triples.items():
        viable=[r for r in specials if all(spoke(r,t) in pal for t in T[1:5])
                and all(sep((0,r),sites[x]) in pal for x in inds)]
        assert viable==[(1,0)]
    print("prime, primitive, nonresidue",P,W,DELTA)
    print("radii, assigned sites, pairs, triples, quadruples",
          len(fresh),len(sites),len(fd),len(triples),quartets)
    print("exhaustive special-plane radii, passing first pooled spoke",
          P*P,len(specials))
    print("sole admissible special radius for each triple", (1,0))
    assert (len(fresh),len(fd),len(triples))==(26,112,54)


if __name__=="__main__":
    main()
