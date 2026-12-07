"""Exact small-defect and box checks for rounded tight-six configurations."""
import itertools
import json
from fractions import Fraction as F


def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comp(n-i,k-1):
                yield (i,)+tail


def profiles(r):
    perm=list(itertools.permutations(range(3)))
    states=0
    orbit=set()
    maxes=[0]*6
    for n0 in range(r+1):
        for row in comp(2*r-2*n0,12):
            e,o,a,b=[row[3*i:3*i+3] for i in range(4)]
            u=n0+sum(a)+sum(b)
            eta=[e[i]-a[i]-o[i]+b[i] for i in range(3)]
            assert sum(eta)%2==0
            delta=sum(eta)//2
            diff=[delta-y for y in eta]
            beta=[F(e[i]+o[i]-a[i]-b[i],2) for i in range(3)]
            zeta=[z-F(r,3) for z in beta]
            assert abs(delta)<=r-n0 and max(map(abs,diff))<=r-n0 and sum(map(abs,beta))<=r-n0
            assert u+sum(e)+sum(o)+n0==2*r
            L=F(2*r,3)+zeta[0]/2+F(3*u,2)
            assert L<=F(7*r,2) and L+zeta[1]<=F(25*r,6) and -zeta[1]-zeta[2]<=F(5*r,3)
            vals=[abs(delta),max(map(abs,diff)),sum(map(abs,diff)),sum(map(abs,beta)),
                  sum(map(abs,diff))+sum(map(abs,beta)),sum(map(abs,diff))+sum(map(abs,beta))+u]
            maxes=list(map(max,maxes,vals))
            orbit.add(min((n0,)+tuple(group[pi] for group in groups for pi in p)
                           for p in perm for groups in [(e,o,a,b),(o,e,b,a)]))
            states+=1
    return {'labelled':states,'dihedral_orbits':len(orbit),'max_opposite_imbalance':str(maxes[1]),
            'max_nine_class_L1':str(maxes[4]),'max_including_exceptions_L1':str(maxes[5])}


def topologies(r):
    E=list(itertools.combinations(range(6),2))
    types=set()
    for num in range(6-r,7):
        for ee in itertools.combinations(E,num):
            g=[set() for _ in range(6)]
            for i,j in ee: g[i].add(j);g[j].add(i)
            if max(map(len,g))>2 or any(g[i]&g[j] for i,j in ee):
                continue
            rem=set(range(6)); out=[]
            while rem:
                v=next(iter(rem)); stack=[v]; cc={v};rem.remove(v)
                while stack:
                    for u in g[stack.pop()]:
                        if u not in cc: cc.add(u);rem.remove(u);stack.append(u)
                out.append(('C' if all(len(g[u])==2 for u in cc) else 'P')+str(len(cc)))
            types.add(tuple(sorted(out)))
    return sorted('+'.join(z) for z in types)


def main():
    assert F(391,20000)+F(17,25*1512)<F(1,50)
    assert F(1512)*F(9,20000)>F(17,25)
    assert F(1,1512)<F(7,100) and F(1,6)-F(13,100)>F(5,3*1512)
    assert F(819,1250)<F(3519,5000)
    cases={str(r):{**profiles(r),'landmark_shapes':topologies(r)} for r in [1,2]}
    assert [(cases[str(r)]['labelled'],cases[str(r)]['dihedral_orbits']) for r in [1,2]]==[(79,13),(1444,155)]
    assert [len(cases[str(r)]['landmark_shapes']) for r in [1,2]]==[4,8]
    print(json.dumps({'cases':cases,'n_per_residue_sufficient':1512,'box_bound':'391/20000+17*r/(25*n)',
        'base_oriented_neighborhood_rule':'8b6128c239454e62f931665fda9488a650b71557'},
        sort_keys=True,indent=2))


if __name__=='__main__':
    main()
