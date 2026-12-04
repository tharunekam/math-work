#!/usr/bin/env python3
"""Fixed-weight shared symmetric moment LP. SciPy separates. Exact rationals certify the answer."""
from fractions import Fraction as F
import sys,json,numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from itertools import combinations_with_replacement as cwr
E=[[0,3],[0,4],[0,5],[0,8],[0,11],[1,4],[1,5],[1,6],[1,8],[1,11],[2,5],[2,6],[2,7],[2,8],[2,11],[3,6],[3,7],[3,9],[3,12],[4,7],[4,9],[4,12],[5,9],[5,12],[6,10],[6,13],[7,10],[7,13],[8,9],[8,13],[8,14],[9,10],[9,15],[10,11],[10,14],[11,12],[11,15],[12,13],[12,14],[13,15],[14,15]]
a=np.array([5,15,201,15,15,98,201,15,35,35,30,128,221,216,5,5],dtype=int)
D=1240; ALL=65535; V=range(16)
P=list(cwr(V,2));ix={p:k for k,p in enumerate(P)}; q=lambda i,j:ix[min(i,j),max(i,j)]
N=[sum(1<<j for u,v in E for j in ((v,) if u==i else (u,) if v==i else ())) for i in V]
def bits(m):return [i for i in V if (m>>i)&1]
def sums(v):
    s=np.zeros(v.shape[:-1]+(65536,),dtype=v.dtype)
    for j in V:s[...,1<<j:2<<j]=s[...,:1<<j]+v[...,j,None]
    return s
m=sums(a);allm=np.arange(65536,dtype=np.int32)
feasible=[allm[((allm>>j)&1==0)&(2*m<=D)&(2*(m+a[j])>=D)] for j in V]
maxind=[i for i in range(1,65536) if all(not(i&N[j]) for j in bits(i)) and all((i>>j)&1 or i&N[j] for j in V)]
# All RHS are stored as integers over one common denominator.
den=24800 # 1240*20; takes 25,400,6400 through coefficients on LHS
ub=[];br=[];names=[];eq=[];er=[];enames=[]
def make(terms):
    row=np.zeros(137,dtype=np.int64)
    for i,c in terms:row[i]+=c
    return row
def put(name,terms,r,iseq=False):
    rhs=F(r)*den
    assert rhs.denominator==1,(name,rhs)
    (eq if iseq else ub).append(make(terms));(er if iseq else br).append(int(rhs));(enames if iseq else names).append(name)
def init():
    for i in V:
        put(('row',i),[(q(i,j),1) for j in V],F(int(a[i]),D),True)
        for j in range(i,16):
            n=q(i,j)
            put(('nonneg',i,j),[(n,-1)],0)
            put(('cap',i,j),[(n,80)],F(17*int(min(a[i],a[j])),D))
            put(('cap_product',i,j),[(n,-6400)],289-1360*F(int(a[i]+a[j]),D))
        for h in [1,2,3,4]:
            put(('tangent',i,h),[(q(i,i),-400)],h*h-40*h*F(int(a[i]),D))
        for I in maxind:
            put(('indep',i,I),[(q(i,j),5) for j in bits(I)],2*F(int(a[i]),D))
        put(('core',i),[(q(i,j),2) for j in range(8)],F(int(a[i]),D))
        put(('balance',i),[(q(i,j),1) for j in bits(38144)]+[(q(i,j),-1) for j in bits(27136)],0)
    put(('density',),[(q(i,j),-50) for i,j in E],-4)
def energy(I,j):
    K=I&N[j]
    row=[(q(i,k),-2) for i,k in E if I>>i&1 and I>>k&1]
    row.extend((q(v,k),2) for v in bits(K) for k in bits(I))
    return row,F(int(m[K]),D)-F(1,25)
bank=set()
def guard(t,I,j):
    key=(t,I,j)
    if key in bank:return
    assert 2*m[I]<=D<=2*(m[I]+a[j]) and not I>>j&1
    row,r=energy(I,j)
    if t=='pair':
        rr,ss=energy(ALL^(I|(1<<j)),j);row+=rr;r+=ss;n=2
    else:n=1
    put(key,row+[(136,n)],r);bank.add(key)
def separate(x):
    Q=np.array([[x[q(i,j)] for j in V] for i in V]);row=sums(Q);ed=np.zeros(65536)
    for j in V:ed[1<<j:2<<j]=ed[:1<<j]+2*row[j,np.arange(1<<j)&N[j]]
    def e(I,j):
        K=I&N[j]
        return ed[I]+m[K]/D-2*sum(((I>>v)&1)*row[v,I] for v in bits(N[j]))
    wins=[]
    for j,I in enumerate(feasible):
        J=ALL^(I|(1<<j));u=e(I,j);v=e(J,j)
        for t,cost in [('single',u),('pair',(u+v)/2)]:
            k=np.argpartition(cost,4)[:4]
            wins += [(float(cost[h]),t,int(I[h]),j) for h in k]
    return sorted(wins)
def exactcert(res):
    from sympy import Matrix,ZZ
    from sympy.polys.matrices import DomainMatrix
    # linprog minimizes -theta. Inequality multipliers are nonpositive.
    nz=np.where(res.ineqlin.marginals < -1e-9)[0]
    ne=np.where(abs(res.eqlin.marginals)>1e-9)[0]
    rows=[ub[k] for k in nz]+[eq[k] for k in ne]
    tags=[names[k] for k in nz]+[enames[k] for k in ne]
    rhs=[br[k] for k in nz]+[er[k] for k in ne]
    # Instead obtain a positive combination of <= rows equal to +theta.
    M=Matrix(np.array(rows).T.tolist());target=Matrix([0]*136+[1])
    v=M.gauss_jordan_solve(target)[0]
    assert not set.union(set(),*(s.free_symbols for s in v))
    vf=[F(int(s.p),int(s.q)) for s in v]
    assert all(z>=0 for z in vf[:len(nz)])
    assert all(sum(z*int(row[i]) for z,row in zip(vf,rows))==(i==136) for i in range(137))
    bound=sum(z*h for z,h in zip(vf,rhs))/den
    cert={'format':'vega-fixed-weight-shared-moment-farkas-v1','weight_denominator':D,'weights':a.tolist(),'max_margin_upper':str(bound),'eligible_directed_mask_pivots':sum(map(len,feasible)),'coefficients':[[list(tag),str(z)] for tag,z in zip(tags,vf) if z]}
    if bound<=0:
        print('EXACT',bound,'coeffs',len(cert['coefficients']),flush=True)
        print(json.dumps(cert,separators=(',',':')),flush=True)
        return True
    return False
def exactprimal(x):
    true=np.outer(a/D,a/D)
    lp=np.array([[x[q(i,j)] for j in V] for i in V])
    for scale in [1,2,3,4,5,10,20,50,100,200,500,1000,5000,10000,100000]:
        Qden=D*scale
        for part in [0.10,0.12,0.15,0.20,0.25,0.05]:
            Q=np.rint(Qden*((1-part)*lp+part*true)).astype(np.int64)
            for i in V:Q[i,i]+=scale*a[i]-sum(Q[i])
            assert np.all(Q==Q.T)
            u=np.array([Q[i,j] for i,j in P]+[0],dtype=np.int64)
            if np.any(np.array(eq)@u*den != Qden*np.array(er)):continue
            if np.any(np.array(ub)@u*den > Qden*np.array(br)):continue
            if 50*sum(Q[i,j] for i,j in E)<=4*Qden:continue
            S=sums(Q);ed=np.zeros(65536,dtype=np.int64)
            for j in V:ed[1<<j:2<<j]=ed[:1<<j]+2*S[j,np.arange(1<<j)&N[j]]
            def energy_int(I,j):
                return ed[I]+scale*m[I&N[j]]-2*sum(((I>>v)&1)*S[v,I] for v in bits(N[j]))
            least=[(10**20,0,0),(10**20,0,0)]
            for j,I in enumerate(feasible):
                J=ALL^(I|(1<<j));u=energy_int(I,j);v=energy_int(J,j)
                for k,g in enumerate((u,u+v)):
                    h=g.argmin()
                    least[k]=min(least[k],(int(g[h]),int(I[h]),j))
            if 25*least[0][0]<=Qden or 25*least[1][0]<=2*Qden:continue
            data={'format':'vega-price-escape-fixed-moment-primal-v1','denominator':Qden,
             'weights_denominator':D,'weights':a.tolist(),'M_upper_triangle_row_order':[int(Q[i,j]) for i,j in P],
             'eligible_directed_mask_pivots':sum(map(len,feasible)),
             'min_single':[list(least[0]),str(F(least[0][0],Qden))],
             'min_paired':[list(least[1]),str(F(least[1][0],Qden))],
             'weighted_pseudodensity':str(F(2*int(sum(Q[i,j] for i,j in E)),Qden))}
            print('PRIMAL exact',Qden,'part',part,'minima',least,flush=True)
            print(json.dumps(data,separators=(',',':')),flush=True)
            return True
    raise RuntimeError('no exact rounding passed')
def main():
    init();guard('single',25663,11);guard('pair',25663,11)
    print('fixed rows',len(ub),'maxind',len(maxind),'eligible',sum(map(len,feasible)),flush=True)
    for it in range(100):
        aeq=csr_matrix(np.array(eq));aub=csr_matrix(np.array(ub))
        obj=np.zeros(137);obj[-1]=-1
        res=linprog(obj,A_ub=aub,b_ub=np.array(br)/den,A_eq=aeq,b_eq=np.array(er)/den,bounds=(None,None),method='highs')
        if not res.success:raise RuntimeError(res.message)
        T=res.x[-1]
        print('round',it,'bank',len(bank),'theta',T,flush=True)
        if T<1e-9 and exactcert(res):return
        wins=separate(res.x)
        print('least single/pair avg',wins[0],flush=True)
        changed=False
        for v,t,I,j in wins:
            if v<F(1,25)+T-1e-9 and (t,I,j) not in bank:guard(t,I,j);changed=True
        if not changed:exactprimal(res.x);return
    raise RuntimeError('round limit')
if __name__=='__main__':main()
