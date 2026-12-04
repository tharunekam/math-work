"""Replay the fixed twist over a prime using independent Padé coefficient arithmetic."""
import itertools,json,hashlib
from pathlib import Path
import sympy as s
P=1000003
BASE=Path(__file__).resolve().parent
INPUT=BASE.parent/'checkpoint-conic'/'elliptic-search'
def conv(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B): C[i+j]=(C[i+j]+a*b)%P
    return C
def fold(polys):
    r=[1]
    for a in polys:r=conv(r,a)
    return r
def coeff(a,i):return a[i] if 0<=i<len(a) else 0
def ratio(A,B,N):
    T=conv(A,B);G=[0]*len(T)
    for i,x in enumerate(A):
        for j,y in enumerate(B):G[i+j]=(G[i+j]+(i-j)*x*y)%P
    F=[1]
    for n in range(1,N+1):
        F.append(sum((G[m]-2*(n-m)*T[m])*F[n-m] for m in range(1,min(n+1,len(T))))*pow(2*n,-1,P)%P)
    return F
def divlin(A,t,n):
    out=[];prior=0
    for i in range(n+1):
        prior=(coeff(A,i)+t*prior)%P;out.append(prior)
    return out
def determinant(M):
    det=1
    for i in range(len(M)):
        j=next((j for j in range(i,len(M)) if M[j][i]%P),None)
        if j is None:return 0
        if j!=i:M[i],M[j]=M[j],M[i];det=-det
        a=M[i][i]%P;det=det*a%P;inv=pow(a,-1,P)
        for j in range(i+1,len(M)):
            v=M[j][i]*inv%P
            for l in range(i+1,len(M)):M[j][l]=(M[j][l]-v*M[i][l])%P
    return det%P
def verify(d,label,rows):
    fac={'I':[1,-1],'O':[1,0],'Z':[1,5],'P':[1,-4],'Q':[1,-3],
         'T':[1,30*pow(11,-1,P)%P,67*pow(11,-1,P)%P]}
    A,B,C=[fold(fac[c] for c in word) for word in label]
    l,j,h=[(d+i-(len(q)-1))//2 for i,q in enumerate([A,B,C])]
    assert min(l,j,h)>=0
    M=[];N=2*d-1;ca=conv(A,[1,5,12])
    s1,s2=ratio(A,B,N),ratio(ca,C,N)
    U,V=divlin(conv(B,s1),1,N),divlin(conv(C,s2),-5,N)
    full=[(x-y)%P for x,y in zip(divlin(A,1,N),divlin(ca,-5,N))]
    categories=[(1,n) for n in range(j+1,d)]+[(2,n) for n in range(h+1,d)]+[(3,n) for n in range(d,2*d)]
    for idx in rows:
        t,n=categories[idx]; row=[]
        for i in range(l+1):
            if t<3:val=coeff(s1 if t==1 else s2,n-i)
            else:
                val=coeff(full,n-i)-sum(s1[e]*coeff(U,n-i-e) for e in range(j-i+1))+sum(s2[e]*coeff(V,n-i-e) for e in range(h-i+1))
            row.append(val%P)
        M.append(row)
    assert len(rows)==l+1
    return determinant(M)
def affine(label):
    v,r=s.symbols('v r'); delta=(11*v*v+30*v+67)/11;c=1+v*(v+5)/12
    fs={'I':v-1,'O':v,'Z':v+5,'P':v-4,'Q':v-3,'T':delta}
    A,B,C=[s.prod(fs[c] for c in t) for t in label];x=r*A-1
    eqs=[]
    for orig,den in [(1+v*x,B),(1+c*x,C)]:
        q,z=s.div(orig,den,v)
        eqs += s.Poly(z,v).all_coeffs()
        if s.degree(q,v)==2:eqs.append(s.discriminant(q,v))
        else:assert s.degree(q,v)==0
    g=s.gcd_list([p for p in eqs if p]);return [str(t) for t in s.ground_roots(g,r) if t]
def expected():
    out=set()
    for d in range(1,32,2):
        for mask in itertools.product((0,1),repeat=5):
            tags=['','','']
            for ch,pair,m in zip('IOZPQ',[(0,1),(0,2),(0,2),(1,2),(1,2)],mask):
                if m:
                    for i in pair:tags[i]+=ch
            if len(tags[0])%2==0 or len(tags[1])%2:continue
            for i in range(3):
                x=tags.copy();x[i]+='T'
                if all(len(word)+word.count('T')<=d+j for j,word in enumerate(x)):out.add((d,tuple(x)))
    return out
def main():
    data=json.loads((INPUT/'twist-1_2.json').read_text()); rows=data['rows']
    assert s.isprime(P) and {(r['d'],tuple(r['label'])) for r in rows}==expected() and len(rows)==364
    out=[];na=0
    for r in rows:
        if r['d']==1:
            assert not affine(r['label'])
            na+=1
        else:
            det=verify(r['d'],r['label'],r['mod_minor_rows']);assert det
            out.append([r['d'],r['label'],det])
    keys=sum((list(map(str,[d,*label,D])) for d,label,D in out),[])
    digest=hashlib.sha256(('\n'.join(keys)+'\n').encode()).hexdigest()
    info=dict(total=len(rows),affine_exact_coprime_eliminants=na,full_rank_modular_minors=len(out),prime=P,ordered_modular_determinant_digest=digest)
    print(info)
    (BASE/'twist-replay.json').write_text(json.dumps(info,indent=2)+'\n')
if __name__=='__main__':main()
