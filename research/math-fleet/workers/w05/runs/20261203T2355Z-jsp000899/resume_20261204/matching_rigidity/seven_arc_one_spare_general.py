from itertools import permutations
from sympy import Poly,QQ,symbols
w=symbols('w');P=lambda a:Poly(a,w,domain=QQ)
T=[P(2),P(w)]
for j in range(2,13):T.append(P(w)*T[-1]-T[-2])
V=[P(0),P(1)]
for j in range(2,7):V.append(T[2]*V[-1]-V[-2])
C=[T[2*j] for j in range(7)]
A=[P(2)-T[2*j] for j in range(1,7)]
G=P(4)-T[2]**2
def run():
 residues={}
 for wild in range(4):
    J=[i for i in range(7) if i!=wild]
    c=[C[j]-C[J[0]] for j in J];v=[V[j]-V[J[0]] for j in J]
    h=c[1]*v[2]-c[2]*v[1]
    oldcache={}
    for index in permutations(range(6)):
        ia=index[:3]; rest=index[3:]
        if ia not in oldcache:
            f1=A[ia[0]]-A[ia[1]];f2=A[ia[0]]-A[ia[2]]
            n=f1*v[2]-f2*v[1];m=c[1]*f2-c[2]*f1
            oldcache[ia]=(n,m)
        n,m=oldcache[ia]
        f=P(0)
        for e,ix in enumerate(rest,3):
            u=c[e]*n+v[e]*m-(A[ia[0]]-A[ix])*h
            f=f.gcd(u)
            if f.degree()==0:break
        if f.degree()==0:continue
        a=A[ia[0]]
        norm=G*(h*h+n*n-n*h*C[J[0]]-m*h*V[J[0]]-a*h*h)+m*m
        f=f.gcd(norm)
        # Congruent grid pins can make these four equations formal identities.
        circle=G*(n*n-h*h)+m*m
        if not f:
            assert not circle
            continue
        f=f.sqf_part()
        f=f.exquo(f.gcd(h*circle*(P(w)-P(2))*G))
        for g,_ in f.factor_list()[1]:
            if g.count_roots(QQ(19,10),2):
                residues.setdefault(g.monic(),[]).append((wild,index))
    print("wild",wild,"running surviving factors",len(residues),flush=True)
 print("general interior factor upper bound",len(residues))
 assert not residues
if __name__=='__main__':run()
