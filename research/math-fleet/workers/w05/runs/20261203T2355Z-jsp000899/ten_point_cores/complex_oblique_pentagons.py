"""Over all complex parameters, compute ten-site candidate patterns from concentric pentagons."""
from pathlib import Path
from itertools import combinations,permutations
import json, sympy as s
from refine_patterns import refinement,matrix
from sympy.polys.matrices import DomainMatrix
D=Path(__file__).parent
K=s.QQ.algebraic_field(s.sqrt(5));o=K.one;q=K.zero;T=K.from_sympy((s.sqrt(5)-1)/2)
cos=[2*o,T,-o-T,-o-T,T];a=2*o-T;b=3*o+T
x,y,r,t=s.symbols('x y r t');pol=lambda expr:s.Poly(s.expand(expr),t,extension=s.sqrt(5))
def checks():
    def form(j,v):
        u,w=v
        return [cos[j],cos[(j-1)%5],w-o,o-u]
    objs=[(a,q),(b,q),(q,a),(q,b)]
    conditions=[[form(j,v) for j,v in zip(ids,hits)] for ids in combinations(range(5),3) for hits in permutations(objs,3)]
    for rr in [a/b,b/a]:
        pal=set([a,b,rr*a,rr*b])
        conditions.extend([form(j,(c,q)),form(k,(d,q)),[q,q,o,rr]] for j,k in combinations(range(5),2) for c,d in permutations(pal,2))
    known={refinement(matrix(v)) for v in json.loads((D/'reconstructed.json').read_text())}
    new=[];tally={};seen=set()
    for rows in conditions:
        M=DomainMatrix(rows,(3,4),K);B,piv=M.rref();B=B.to_list()
        if 3 in piv:continue
        if len(piv)<2:raise ValueError(rows)
        free=[i for i in range(3) if i not in piv]
        V=[None]*3
        for j in free:V[j]=t
        for i,j in enumerate(piv):V[j]=K.to_sympy(B[i][3])-sum(K.to_sympy(B[i][k])*V[k] for k in free)
        X,Y,R=V;N=pol(X*X+K.to_sympy(T)*X*Y+Y*Y-R)
        if not free and not N.is_zero:continue
        if free and N.is_zero:raise ValueError('unspecialized')
        ff=[z.monic() for z,e in N.factor_list()[1]] if free else [pol(t)]
        for f in ff:
            Vc=tuple(pol(v).rem(f) for v in V)
            if (f,Vc) in seen:continue
            seen.add((f,Vc))
            X,Y,R=Vc
            if R.is_zero:continue
            vals=[pol(1)+R-X*K.to_sympy(cos[j])-Y*K.to_sympy(cos[(j-1)%5]) for j in range(5)]
            old=[pol(K.to_sympy(i)) for i in (a,b)]
            lens=[]
            for i,j in combinations(range(10),2):
                if i//5==j//5:
                    k=min((i-j)%5,(j-i)%5)-1
                    d=old[k]*R if i>=5 else old[k]
                else:d=vals[(i-j)%5]
                lens.append(d.rem(f))
            distinct=list(dict.fromkeys(lens))
            if len(distinct)>6 or any(z.is_zero for z in distinct):continue
            m=[[0]*10 for _ in range(10)]
            for e,(i,j) in zip(lens,combinations(range(10),2)):m[i][j]=m[j][i]=distinct.index(e)+1
            key=refinement(m);z='known' if key in known else 'new';tally[z]=tally.get(z,0)+1
            if z=='new':
                new.append({'xyr':[str(v.as_expr()) for v in Vc],'minimal_factor':str(f.as_expr()),'palette':[str(v.as_expr()) for v in distinct],'matrix':m,'refinement':key});known.add(key)
    return {'constraint_count':len(conditions),'algebraic_descriptions':len(seen),'candidates':tally,'new':new}
if __name__=='__main__':print(json.dumps(checks(),indent=2))
