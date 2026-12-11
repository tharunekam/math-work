"""Exact odd-prime marked primitive sign and trace budgets."""
import json
import numpy as np
import networkx as nx


def rref(M, p):
    M = M.copy() % p
    piv = []
    r = 0
    for j in range(M.shape[1]):
        ids = np.flatnonzero(M[r:, j])
        if not len(ids):
            continue
        i = r + ids[0]
        M[[i, r]] = M[[r, i]]
        M[r] = M[r] * pow(int(M[r, j]), -1, p) % p
        c = M[:, j].copy()
        c[r] = 0
        M = (M - c[:, None] * M[r]) % p
        piv.append(j)
        r += 1
        if r == len(M):
            break
    return M, piv


def rank(M, p):
    return len(rref(M, p)[1])


def null(M, p):
    R, piv = rref(M, p)
    free = [i for i in range(M.shape[1]) if i not in piv]
    N = np.zeros((M.shape[1], len(free)), dtype=np.int64)
    N[free, np.arange(len(free))] = 1
    if piv:
        N[piv, :] = -R[:len(piv), free] % p
    assert not np.any(M @ N % p)
    return N


def paired(B, g, p):
    v = np.ones((len(B), 1), dtype=np.int64)
    w = g.reshape(-1, 1) % p
    X, Z = [], []
    for _ in range(len(B)):
        X.extend((v, w))
        Z.extend((w, B @ v % p))
        v, w = B @ v % p, B @ w % p
    X, Z = np.hstack(X), np.hstack(Z)
    assert rank(np.vstack((X, Z)), p) == rank(X, p)
    assert np.array_equal(X.T @ Z % p, Z.T @ X % p)
    assert np.array_equal(Z.T @ Z % p, X.T @ B @ X % p)
    return X, Z


def stats(K, Q, W, p):
    # W consists of representatives in ker D^j; K^T Q detects quotient classes.
    piv = rref(K.T @ Q @ W, p)[1]
    C = W[:, piv]
    d = len(piv)
    rho = d - rank(C.T @ Q @ C, p)
    return d, rho


def primitive(B, g, p, A=None):
    n = len(B)
    I = np.eye(n, dtype=np.int64)
    X, Z = paired(B, g, p)
    out = []
    for mu in range(1, (p+1)//2):
        lam = mu*mu % p
        D = (B - lam*I) % p
        Q = I
        for j in range(1, n+1):
            P = D @ Q % p
            K = null(P, p)
            if K.shape[1] == 0:
                break
            b = rank(K.T @ Q @ K, p)
            if b:
                N = null(P @ X % p, p)
                plus = (Z + mu*X) @ N % p
                minus = (Z - mu*X) @ N % p
                assert not np.any(P @ plus % p) and not np.any(P @ minus % p)
                dp, rp = stats(K, Q, plus, p)
                dm, rm = stats(K, Q, minus, p)
                assert not np.any(plus.T @ Q @ minus % p)
                lo, hi = dp+rp, b-dm-rm
                if A is not None:
                    tp = rank(K.T @ Q @ (A+mu*I) @ K, p)
                    tm = rank(K.T @ Q @ (A-mu*I) @ K, p)
                    assert tp+tm == b and lo <= tp <= hi
                out.append(dict(lam=lam, mu=mu, j=j, b=b, dp=dp, rp=rp, dm=dm, rm=rm, lo=lo, hi=hi))
            if rank(D @ P % p, p) == rank(P, p):
                break
            Q = P
    return out


def trace_sets(profile, p):
    un, mark = {0}, {0}
    for z in profile:
        b, j, mu, lo, hi = (z[k] for k in ('b','j','mu','lo','hi'))
        un = {(x+j*mu*(2*t-b))%p for x in un for t in range(b+1)}
        mark = {(x+j*mu*(2*t-b))%p for x in mark for t in range(lo,hi+1)}
    return sorted(un), sorted(mark)


def control(irregular):
    G = nx.disjoint_union(nx.cycle_graph(6), nx.cycle_graph(4))
    M = np.zeros((10,10), dtype=np.int64)
    for i, (u,v) in enumerate(G.edges()):
        M[i,u] = M[i,v] = 1
    if irregular:
        H = nx.Graph(); H.add_nodes_from(range(10))
        for i,(u,v) in enumerate(nx.complete_graph(4).edges(),4):
            H.add_edge(u,i); H.add_edge(v,i)
        N = np.zeros((20,20),dtype=np.int64)
        N[:10,:10] = M; N[10:,10:] = nx.to_numpy_array(H,dtype=np.int64)
        M = N
    g = M.sum(0); h = M.sum(1); P = M.T @ M
    assert np.array_equal(g,h) and g.sum()%2 == 0 and min(g)==2
    assert np.max(P-np.diag(g)) <= 1 and np.max(M@M.T-np.diag(h))<=1
    p=5; B=P%p; I=np.eye(len(B),dtype=np.int64)
    assert np.array_equal(np.linalg.matrix_power(B,5)%p,B)
    eig=[]
    for lam in range(5):
        E=(I-np.linalg.matrix_power(B-lam*I,4))%5
        b=rank(E,5)
        if lam in (0,2,3):
            assert not np.any(E@g%5) and not np.any(E@np.ones(len(g),dtype=np.int64)%5)
        if lam in (2,3): assert b%2==0
        eig.append(b)
    profile=primitive(B,g,p)
    un,mark=trace_sets(profile,p)
    assert 0 in un and 0 not in mark and all(z['lo']<=z['hi'] for z in profile)
    return dict(order=len(g),degrees=g.tolist(),gram=P.tolist(),incidence=M.tolist(),eigen_multiplicities=eig,profile=profile,unmarked_trace=un,marked_trace=mark)


def run():
    counts=dict(graphs=0,irregular=0,primitive_checks=0,positive_radicals=0,strict_sign_bounds=0,split_semisimple_graph_prime_checks=0)
    for G in nx.graph_atlas_g():
        if not G: continue
        A=nx.to_numpy_array(G,dtype=np.int64);g=A.sum(0);B=A@A
        if np.max(B-np.diag(g))>1:continue
        counts['graphs']+=1;counts['irregular']+=int(len(set(g))>1)
        for p in (3,5,7):
            profile=primitive(B%p,g,p,A%p)
            counts['primitive_checks']+=len(profile)
            counts['positive_radicals']+=sum(z['rp']+z['rm']>0 for z in profile)
            counts['strict_sign_bounds']+=sum(z['lo']>0 or z['hi']<z['b'] for z in profile)
            if np.array_equal(np.linalg.matrix_power(B%p,p)%p,B%p):
                assert 0 in trace_sets(profile,p)[1]
                counts['split_semisimple_graph_prime_checks']+=1
    return dict(counts=counts,regular=control(False),irregular=control(True),scope='Exact integer modular checks; prescribed disconnected Gram controls, not full Ramsey witnesses.')


if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
