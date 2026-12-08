# Spectral stability on the polarization boundary

Independent continuation of MinorityPolarization.md under operations generation 5, run w16-spectral-stability-20261205t1903z. This is a written graph-theoretic proof, not an accepted Lean result or a solution of the parent Ramsey question.

## Finite graph-consistency inequality

Use the notation of MinorityPolarization: A is the majority low-red-degree class, M=|A|, B is the other class, L=|B|. Every distinct pair in A has total red codegree at most p, as proved from the mixed arbitrary-pin cap. Assume L<=p and M>0. Let H be the real symmetric zero-diagonal red adjacency matrix on A, d_i its row sums, d the average of d_i, and D the number of blue cross edges. Set t=p-L, F=2(M-1)D, and

    Delta=t M(M-1)-M d^2+M d.

Then, with J the M-by-M all-ones matrix,

    ||H^2-tJ||_F^2 <= p(2F+Delta)+sum_i (d_i-t)^2.       (S)

No probability or regularity assumption is needed. In fact this finite assertion holds for any graph and any partition having the stated total codegree cap on A.

Proof. Write C=H^2. For i≠j, C_ij is their internal red codegree; 0<=C_ij<=p. If m_i is the number of blue edges from i to B, at least L-m_i-m_j vertices in B are red to both i and j. Thus C_ij-t<=m_i+m_j. Summing positive parts over ordered distinct pairs yields P:=sum (C_ij-t)_+<=F. By ordered-walk counting, sum_{i≠j} C_ij=sum_i d_i^2-Md>=Md^2-Md by Cauchy–Schwarz. Hence the signed sum sum_{i≠j}(t-C_ij)<=Delta, and the absolute sum is at most 2F+Delta. Since 0<=t<=p and 0<=C_ij<=p, each off-diagonal squared deviation is at most p times its absolute deviation. Finally C_ii=d_i exactly. This proves (S), including cases where Delta is negative.

## Equality-boundary stability

Consider any sequence of graphs satisfying all three arbitrary-pin constraints, p→∞, with N(log p)^2/p^3→c>0, L/p→lambda, and **lambda+4c=1**. Then the majority red graph is sparse spectrally quasirandom in the following precise sense:

    d ~ sqrt(t M),   t=p-L ~ 4c p,
    sum_i (d_i-d)^2 = o(p M^2),
    ||H^2-tJ||_F = o(p M),
    ||H - (d/M) J||_op = o(d).                           (Q)

In particular every pair of vertex subsets S,T of the majority class, including overlapping subsets, satisfies the uniform discrepancy estimate

    |sum_{i in S,j in T} H_ij - d |S||T|/M|
       <= o(d) sqrt(|S||T|).

This gives relative asymptotic edge-density uniformity for all subsets with size a fixed positive fraction of M. The second and subsequent singular values of H are o(d).

Proof. MinorityPolarization gives L=O(p), M~N and d^2/(Mp)→4c: its sampling lower bound gives the liminf 4c, while its internal codegree budget gives limsup 1-lambda=4c. The cross-edge inequality there gives D=o(pM). Indeed if lambda=0, D<=ML=o(pM); if lambda>0, the normalized blue cross density v obeys v^2<=1/L+p/M=o(1), so D=vML=o(pM). Consequently F=o(pM^2). Also t/p→1-lambda=4c>0 and Delta=o(pM^2), since d/M→0. The off-diagonal absolute deviation sum is o(pM^2) by the finite proof.

The total internal degree-square sum equals sum_{i≠j} C_ij+Md=(t+o(p))M^2; here Md=o(pM^2). Subtract Md^2=(t+o(p))M^2 to get the variance assertion. In particular sum_i d_i^2=O(pM^2); thus sum_i(d_i-t)^2<=2sum_i d_i^2+2Mt^2=o(p^2 M^2). Inequality (S) now gives the Frobenius claim.

For a real unit vector y orthogonal to e=1/sqrt(M) (the constant unit vector), ||Hy||^2=y^T(H^2-tJ)y<=||H^2-tJ||_op<=||H^2-tJ||_F=o(pM). Also ||He-de||^2=(1/M)sum_i(d_i-d)^2=o(pM). For any unit vector x=alpha e+y with y orthogonal to e, the triangle inequality therefore bounds ||(H-d ee^T)x|| by o(sqrt(pM)), uniformly in x. Since d~sqrt(tM) and t~4cp, this is o(d). Taking indicator vectors gives the stated discrepancy. The singular-value claim follows from the operator-norm approximation by a rank-one matrix (or the min-max characterization).

## Scope and why it matters

The previous polarization bound alone did not force the internal degree distribution or simultaneous codegree distribution to concentrate. The equality boundary now requires near saturation of the whole red codegree matrix, even after the minority class consumes a linear portion of the codegree budget. Any construction saturating the upper constant 1/4 must in particular be almost regular in this spectral sense. This is a necessary condition, not an existence proof or a strict improvement to the constant. Relative mixing at linear-sized subsets is too weak to rule out blue K_{p,p+2} at this scale. The finite inequality (S) can be used with actual clique-pin codegree estimates only where the hypotheses can be proved; arbitrary pins cannot replace monochromatic cliques in the parent problem. The diagonal Ramsey limit and value are still open.

## Exact finite replay

The following standalone Python enumerator checks the pair inequality, positive deviation bound, absolute deviation bound, and squared deviation bound with integer arithmetic. It deliberately uses the weakest cap needed for (S), not the stronger three arbitrary-pin assumptions. Independent execution of the equivalent JS enumeration during this run covered 33,866 labeled graphs, 67,732 parameter cases and 1,217,588 assertions, all passed. This is finite sanity testing only; the proof above supplies the general statement. No Lean compiler or subagent was available in this session; there is no kernel receipt for (S) or (Q).

```python
from itertools import combinations
graphs = cases = assertions = 0
for n in range(2, 7):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        g = [[0]*n for _ in range(n)]
        for k, (i,j) in enumerate(pairs):
            g[i][j] = g[j][i] = (mask >> k) & 1
        a = [i for i in range(n) if 2*sum(g[i]) <= n-1]
        b = [i for i in range(n) if i not in a]
        if len(a) < len(b):
            a,b = b,a
            g = [[int(i != j)-g[i][j] for j in range(n)] for i in range(n)]
        M,L = len(a),len(b)
        di = [sum(g[i][j] for j in a) for i in a]
        mi = [sum(1-g[i][j] for j in b) for i in a]
        D,S = sum(mi),sum(di)
        C = [[sum(g[i][k]*g[j][k] for k in a) for j in a] for i in a]
        p = max([2,L]+[sum(g[i][k]*g[j][k] for k in range(n))
                      for i in a for j in a if i != j])
        graphs += 1
        for P in (p,p+1):
            t = P-L
            F = 2*(M-1)*D
            deltaM = t*M*M*(M-1)-S*S+M*S
            vs = []
            for i in range(M):
                for j in range(M):
                    if i != j:
                        v = C[i][j]-t
                        assert v <= mi[i]+mi[j]
                        vs.append(v)
            assert sum(max(v,0) for v in vs) <= F
            assert M*sum(abs(v) for v in vs) <= 2*M*F+deltaM
            assert M*sum(v*v for v in vs) <= P*(2*M*F+deltaM)
            cases += 1
            assertions += 3+len(vs)
print(graphs,cases,assertions)
```
