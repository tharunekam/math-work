"""Exact diagonal-power rank and trace-zero square-root separation audit."""
import itertools, json, random, warnings
import networkx as nx
import numpy as np
import sympy as S
warnings.filterwarnings('ignore', category=Warning)
x = S.Symbol('x')

def rank(M, p):
    M = np.array(M, dtype=np.int64).copy() % p
    a = 0
    for j in range(M.shape[1]):
        r = next((i for i in range(a, len(M)) if M[i,j]), None)
        if r is None: continue
        M[[r,a]] = M[[a,r]]
        M[a] = M[a] * pow(int(M[a,j]), -1, p) % p
        for i in range(a+1, len(M)):
            if M[i,j]: M[i] = (M[i]-M[i,j]*M[a]) % p
        a += 1
        if a == len(M): break
    return a

def stats(B, p):
    n = len(B); P = np.eye(n, dtype=np.int64); ds = []; fs = []
    for _ in range(n):
        ds.append(P.diagonal().copy()); fs.append(P.ravel().copy())
        P = P @ B % p
    return rank(ds,p), rank(fs,p)

def incidence(n, d, index):
    rng = random.Random(431+n)
    offs = {4:[0,1,4,6], 6:[0,1,4,10,12,17]}[d]
    rows = [set((i+j)%n for j in offs) for i in range(n)]
    k = -1
    for i in range(200000):
        a,b = rng.sample(range(n),2)
        u = rng.choice(sorted(rows[a])); v = rng.choice(sorted(rows[b]))
        if u in rows[b] or v in rows[a]: continue
        A = rows[a]-{u}|{v}; C = rows[b]-{v}|{u}
        if any(len(A&rows[j])>1 or len(C&rows[j])>1 for j in range(n) if j not in (a,b)): continue
        rows[a],rows[b] = A,C
        if i%5 == 0:
            k += 1
            if k == index:
                return np.array([[int(j in r) for j in range(n)] for r in rows],dtype=np.int64)
    raise AssertionError('incidence replay failed')

def poly(v,p): return S.Poly(v,x,modulus=p)

def trace_zero_root(B,d,p):
    n = len(B); P = poly(S.Matrix(B).charpoly(x).as_expr(),p)
    entries = []
    for f,m in S.factor_list(P)[1]:
        if f.degree()==1 and f.eval(d*d)==0:
            assert m==2 and n==p
            roots = [poly(d+(x-d*d)*pow(2*d,-1,p),p)%(f**m)]
        else:
            assert m==1 and f.eval(0)!=0
            split = S.factor_list(poly(f.as_expr().subs(x,x*x),p))[1]
            assert len(split)==2 and all(g.degree()==f.degree() and z==1 for g,z in split)
            g = split[0][0]
            ev = poly(sum(c*x**(i[0]//2) for i,c in g.terms() if i[0]%2==0),p)
            od = poly(sum(c*x**(i[0]//2) for i,c in g.terms() if i[0]%2==1),p)
            r = (-ev*S.invert(od,f))%f; roots = [r,-r]
        q = P.exquo(f**m)
        entries.append([r*q*S.invert(q,f**m)%P for r in roots])
    I = np.eye(n,dtype=np.int64)
    for terms in itertools.product(*entries):
        H = sum(terms,poly(0,p))%P
        C = np.zeros_like(B)
        for a in H.all_coeffs(): C = (C@B+int(a)*I)%p
        if int(C.trace())%p: continue
        assert C.T.tolist()==C.tolist() and np.array_equal(C@C%p,B%p)
        assert np.all(C.sum(axis=1)%p==d%p)
        assert np.any(C.diagonal()%p)
        return list(map(int,H.all_coeffs())),list(map(int,C.diagonal()))
    raise AssertionError('no trace-zero root found')

ACTUAL23 = [1050240,266400,1052944,2135040,197636,1605634,663808,4259843,786500,14337,2097177,303616,526,4196928,7602176,133160,4325520,98384,18690,2097504,16421,541704,90240]

def main():
    out=[]; checks=cyclic=0; controls=[]
    for n,d,index in [(19,4,35),(29,4,8),(59,6,18),(67,6,2)]:
        R=incidence(n,d,index); B=R@R.T
        assert np.all(R.sum(axis=0)==d) and np.all(R.sum(axis=1)==d)
        assert np.all(B.diagonal()==d) and np.max(B-d*np.eye(n,dtype=np.int64))<=1
        det=int(S.Matrix(R).det()); assert det
        dr,mr=stats(B,n); assert (dr,mr)==(n-3,n)
        root,diag=trace_zero_root(B,d,n)
        out.append(dict(n=n,d=d,leave_degree=n-1-d*(d-1),incidence_det=det,gram_det=det*det,diag_rank=dr,power_rank=mr,rows=[sum(int(R[i,j])<<j for j in range(n)) for i in range(n)],trace_zero_root=root,root_diagonal=diag))
    graphs=list(nx.graph_atlas_g())+[nx.cycle_graph(n) for n in range(5,24)]+[nx.petersen_graph(),nx.heawood_graph(),nx.dodecahedral_graph()]
    G=nx.Graph(); G.add_nodes_from(range(23)); G.add_edges_from((i,j) for i,r in enumerate(ACTUAL23) for j in range(23) if r>>j&1)
    graphs.append(G)
    for G in graphs:
        n=len(G)
        if n<6: continue
        A=nx.to_numpy_array(G,dtype=np.int64); d=int(A[0].sum()); B=A@A
        if not d or not np.all(A.sum(axis=1)==d) or np.max(B-d*np.eye(n,dtype=np.int64))>1: continue
        for p in sorted(set([3,5,7,11]+([n] if S.isprime(n) else []))):
            dr,mr=stats(B,p); checks+=1
            if mr==n:
                cyclic+=1; assert dr<=n-4
                if n==23 and d==4: controls.append(dict(n=n,d=d,p=p,diag_rank=dr,power_rank=mr))
    assert cyclic>0 and any(c['diag_rank']==c['n']-4 for c in controls)
    print(json.dumps(dict(candidates=out,actual_tests=checks,actual_cyclic_tests=cyclic,sharp_controls=controls,passed=True),indent=2))

if __name__=='__main__': main()
