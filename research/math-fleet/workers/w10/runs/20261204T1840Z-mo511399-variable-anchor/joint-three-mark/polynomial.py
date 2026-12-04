"""Complete Q[c]-polynomial marks, global derivative bound and exact arithmetic."""
import itertools,json,math
import sympy as s
C=s.symbols('c')
def P(f):return s.Poly(f,C,domain=s.QQ)
def rational_square(q):
    return q>=0 and math.isqrt(int(q.p))**2==q.p and math.isqrt(int(q.q))**2==q.q
def squareclass(f):
    coef,fs=f.sqf_list()
    H=P(1)
    for g,e in fs:
        if e%2:H*=g
    return coef,H

def detmod(A,p):
    A=[row[:] for row in A];det=1
    for i in range(len(A)):
        k=next((j for j in range(i,len(A)) if A[j][i]%p),None)
        if k is None:return 0
        if k!=i:A[i],A[k]=A[k],A[i];det=-det
        piv=A[i][i];det=det*piv%p;iv=pow(piv,-1,p)
        for j in range(i+1,len(A)):
            q=A[j][i]*iv%p
            for z in range(i,len(A)):A[j][z]=(A[j][z]-q*A[i][z])%p
    return det%p
def sqrt_series(D,n,p=None):
    coeff=D.all_coeffs();a=[1]
    for j in range(1,n+1):
        z=coeff[j] if j<len(coeff) else 0
        if p and z:z=int(z.p)*pow(int(z.q),-1,p)%p
        t=z-sum(a[i]*a[j-i] for i in range(1,j))
        a.append(t*pow(2,-1,p)%p if p else s.Rational(t,2))
    return a
def quartic(D):
    p=1_000_000_007;ss=sqrt_series(D,29,p)
    out=[];dets={}
    for d in range(2,16):
        rows=range(d+1,2*d); cols=range(d-1)
        mat=[[ss[i-j] for j in cols] for i in rows]
        de=detmod(mat,p);dets[d]=de
        if de: continue
        exact=sqrt_series(D,2*d-1)
        ns=s.Matrix([[exact[i-j] for j in cols] for i in rows]).nullspace()
        assert len(ns)<=1
        for vec in ns:
            H=P(sum(vec[j]*C**(d-2-j) for j in cols))
            if H.degree()!=d-2:continue
            Y=P(sum(sum(vec[j]*exact[i-j] for j in cols if i>=j)*C**(d-i) for i in range(d+1)))
            K=Y*Y-D*H*H
            assert K.degree()==0
            if rational_square(K.LC()):
                r=s.sqrt(K.LC())
                out.extend([Y.mul_ground(1/r),Y.mul_ground(-1/r)])
    return out,dets
def solve(a,b,x,z):
    markers=[s.Rational(a),s.Rational(b),-s.Rational(1,x),-s.Rational(1,z)]
    fullD=P(s.prod(C-i for i in markers));Y4,dets=quartic(fullD)
    sets=[(fullD,Y4)]
    for i,j in itertools.combinations(markers,2):
        D=P((C-i)*(C-j));l=P((2*C-i-j)/(i-j));z0,z1=P(1),l;ys=[]
        for d in range(1,12):
            ys.extend((z1,-z1));z0,z1=z1,2*l*z1-z0
        sets.append((D,ys))
    fs=[P((1+a*t)*(1+b*t)*(1+C*t)) for t in (x,z)]
    group=[squareclass(g) for g in [P(1),fs[0],fs[1],fs[0]*fs[1]]]
    hits=[]
    for D,Ys in sets:
        for Y in Ys:
            X=((b-a)*Y-P(a+b)).mul_ground(s.Rational(1,2*a*b))
            q,H=squareclass(a*b*D*(P(1)+P(C)*X))
            for mask,(r,J) in enumerate(group):
                if H==J and rational_square(q*r):
                    F=(P(1)+a*X)*(P(1)+b*X)*(P(1)+P(C)*X)
                    g=[P(1),fs[0],fs[1],fs[0]*fs[1]][mask]
                    sq,J=squareclass(F*g)
                    assert J==P(1) and rational_square(sq)
                    hits.append({'x':str(X.as_expr()),'degree':X.degree(),'mask':mask})
    assert any(P(s.sympify(h['x']))==P((C-a-b)/(a*b)) for h in hits)
    return {'a':a,'b':b,'anchors':[x,z],'constants':[0,x,z],'zero_factor_constant_sections':list(map(str,[-s.Rational(1,a),-s.Rational(1,b)])),'branch_places':list(map(str,markers)),
            'quartic_pade_det_mod_1000000007':dets,'quartic_Ys':len(Y4),'quadratic_Ys':132,'nonconstant':hits}
if __name__=='__main__':
    from pathlib import Path
    fams=set()
    for row in json.loads((Path(__file__).parent/'chords.json').read_text()):
        for out in row['models_with_new_marks']:
            if any(v[0].startswith('0+T') for v in out['new'].values()):
                fams.add(tuple(out['abc'][:2]+row['anchors']))
    print(json.dumps([solve(*fam) for fam in sorted(fams)],indent=2))
