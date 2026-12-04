from itertools import permutations
from sympy import Poly,QQ,symbols
w=symbols('w');P=lambda a:Poly(a,w,domain=QQ)
T=[P(2),P(w)]
for j in range(2,15):T.append(P(w)*T[-1]-T[-2])
old=[P(2)-T[2*j] for j in range(2,8)]
def run():
 residues={}
 total=0
 for q in range(1,8):
    inds=sorted(set(abs(2*j-q) for j in range(8)))
    for wild in [None]+inds:
      use=[j for j in inds if j!=wild]
      h=T[use[0]]-T[use[1]]
      for ia,ib in permutations(range(6),2):
        n=old[ib]-old[ia]
        total+=1
        rhs=lambda a,j:h*h*(P(1)-a)+n*n-n*h*T[j]
        f=rhs(old[ia],use[0])
        if not n or not (n*n-h*h):continue
        assert not f.is_zero
        f=f.sqf_part()
        f=f.exquo(f.gcd(h*n*(n*n-h*h)*P(w)))
        for j in use[2:]:
            if f.degree()<=0:break
            z=P(1)
            for a in old:z=(z*rhs(a,j)).rem(f)
            f=f.gcd(z)
        for g,_ in f.factor_list()[1]:
            if g.count_roots(0,QQ(1,2)):
                residues.setdefault(g.monic(),[]).append((q,wild,ia+2,ib+2))
 print("axis cases",total,"interior factor upper bound",len(residues))
 for g,rs in residues.items():print(g.as_expr(),len(rs),rs)
if __name__=='__main__':run()
