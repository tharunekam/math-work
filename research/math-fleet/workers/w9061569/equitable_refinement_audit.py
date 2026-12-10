import json, itertools
import numpy as np
import networkx as nx

def audit():
    out={'graphs':0,'constant_degree_sets':0,'commutator_checks':0,'energy_checks':0,'positive_energy':0,'partition_variance_checks':0,'t28_row_profiles':{},'five_class_profiles':[]}
    for g in nx.graph_atlas_g():
        n=len(g)
        if not n: continue
        A=nx.to_numpy_array(g,dtype=np.int64); P=A@A
        L=(P==0).astype(np.int64);np.fill_diagonal(L,0)
        if np.any((P-np.diag(np.diag(P)))>1):continue
        deg=A.sum(axis=1);out['graphs']+=1
        for k in np.unique(deg):
            U=np.flatnonzero(deg==k); W=np.flatnonzero(deg!=k)
            C=A[np.ix_(U,U)]; B=L[np.ix_(U,U)]
            E=A[np.ix_(U,W)]; F=L[np.ix_(U,W)]
            K=B@C-C@B
            assert np.array_equal(K,E@F.T-F@E.T)
            assert np.abs(K).sum()<=2*(E.sum(0)*F.sum(0)).sum()
            out['constant_degree_sets']+=1;out['commutator_checks']+=1
            D=int(C.sum(0).max())
            for mask in range(1<<len(U)):
                x=np.array([(mask>>i)&1 for i in range(len(U))],dtype=np.int64)
                f=C@x
                for q in (0,int(k),len(U)):
                    r=B@x-q*x; e=B@f-q*f
                    assert np.abs(e).sum()<=np.abs(K).sum()+D*np.abs(r).sum()
                    energy=int(((f[:,None]-f[None,:])**2*B).sum()//2)
                    assert energy==int((B.sum(1)*f*f).sum()-f@B@f)
                    assert energy<=D*D*np.abs(B.sum(1)-q).sum()+D*(np.abs(K).sum()+D*np.abs(r).sum())
                    out['energy_checks']+=1;out['positive_energy']+=energy>0
    # Exact integer variance lower bound, no floating arithmetic.
    for n in range(1,7):
        for x in itertools.combinations_with_replacement(range(7),n):
            S=sum(x);T=sum(a*a for a in x);a,r=divmod(S,n)
            assert n*T-S*S>=r*(n-r)
            out['partition_variance_checks']+=1
    for name,f,eta in [('T',-10,0),('V0',0,1),('V1',1,1)]:
        d=24+f-eta;target=8+4*(f-eta)
        rows=[(a,b,d-a-b) for a in range(d+1) for b in range(d-a+1) if -10*a+d-a-b==target]
        out['t28_row_profiles'][name]=rows
    assert out['t28_row_profiles']=={'T':[(4,2,8)],'V0':[(0,19,4),(1,8,14)],'V1':[(0,16,8),(1,5,18)]}
    for x in range(1,16):
        y=16-x
        for a in range(6):
            for b in range(a+1,6):
                if a*x+b*y==24 and all([x%2==0,y%2==0,x*a%6==0,y*b%6==0,x*(5-a)%4==0,y*(5-b)%4==0]):
                    out['five_class_profiles'].append([x,y,a,b])
    assert out['five_class_profiles']==[[4,12,0,2],[8,8,0,3],[12,4,1,3]]
    a=np.array([2,6,4,4,12]);D=np.array([[4,0,2,2,6],[0,19,0,0,4],[1,0,8,5,9],[1,0,5,18,0],[1,2,3,0,18]])
    assert (a[:,None]*D==a[None,:]*D.T).all()
    assert D.sum(1).tolist()==[14,23,23,24,24]
    f=np.array([-10,0,0,1,1]);eta=np.array([0,1,1,1,1]);assert (D@f==8+4*(f-eta)).all()
    out['abstract_quotient_control']={'masses':a.tolist(),'degrees':D.tolist()}
    return out
if __name__=='__main__':
    print(json.dumps(audit(),indent=2,sort_keys=True))
