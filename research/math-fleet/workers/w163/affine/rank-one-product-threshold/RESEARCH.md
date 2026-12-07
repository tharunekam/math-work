# Recovered random rank-one product threshold and compatible overlap law

Reconstructed from the prior locally checked archive w163_rank_one_product_threshold.zip (the full original RESEARCH.md has SHA256 392e540fdced9da0b80ae09aebb6df696cea880e61f30c8f11fa5e54c6a2f4e9). This is a condensed recovery, not a byte-identical copy of that note. The prior archive was blocked from remote publication by rate limiting; the audit has been replayed. Research only, no external priority claim or root proof.

Let f,g be independent fair labels on direction planes of V=F2^a and Q=F2^m, and h independent fair bits on V* x Q*, where * deletes zero. Use f for triples all in one quotient fiber, g for triples with three distinct quotient points, and h(v+v',z+z') for triples with exactly two points of quotient z (internal coordinates v,v') and one of quotient z'. Put P_j=2^j-1, L_j=P_j(P_j-1)/6, D_j=L_j-P_j+j.

For subspace products A x U with dimensions s,d>=1, zero-monochromaticity is equivalent to setting all f planes of A, all g planes of U, and all h bits on A* x U* to zero. Thus its probability is 2^-C(s,d), where C(i,j)=L_i+L_j+P_i P_j. If two products have intersection dimensions i,j in the two factors, their shared required bits number C(i,j) exactly; the normalized joint probability is 2^C(i,j).

## Sharp three-corner threshold

Assume s,d=O(log(min(a,m))) and a,m tend to infinity. If L_s<=(1-eps)sa, L_d<=(1-eps)dm, C(s,d)<=(1-eps)(sa+dm), then with high probability a zero product exists. If any cost exceeds its corresponding budget with factor 1+eps, with high probability none exists. Proof: the normalized variance sum excludes (i,j)=(0,0), since that overlap has covariance zero. Gaussian counting bounds the probability of overlaps at least i,j by K^2 2^[-i(a-2s+i)-j(m-2d+j)] (use 1 when an overlap is zero). With alpha=i/s,beta=j/d, monotonicity of L_i/i and P_i/i gives
 C(i,j) <= alpha(1-beta)L_s + (1-alpha)beta L_d + alpha beta C(s,d)
 <= (1-eps)(ia+jm).
The first inequality holds also at a zero index. Each term in the variance sum is <=K^2 2^[-eps(ia+jm)/2] for large dimensions, giving o(1). The converse is Markov applied separately to the two marginal zero-flat counts and to the product count; each Gaussian count [n k]_2 is <=K 2^[k(n-k)]. This uses ordinary Gaussian incidence and second moments, not a new Ramsey upper bound.

For a=m=M, s=d=t, q=2^t, the boundary is M~2q^2/(3t); choosing dyadic q of order sqrt(M log M) with small fixed prefactor gives compatible sets of size Omega(M log M) on 2^(2M) vertices.

## Exact full compatibility (not just all-zero)

For any binary linear j-space, a compatible plane labeling is precisely a direction-edge coboundary delta k, k on nonzero points. To see this, extend the labeling to a symmetric function b(x,y) equal to its plane label on independent x,y and zero otherwise. Even tetrahedron parity on 0,x,x+y,x+y+z gives b(x,y)+b(x+y,z)=b(y,z)+b(x,y+z); degenerate cases cancel directly. The law (x,e)+(y,e')=(x+y,e+e'+b(x,y)) defines an abelian group of exponent two. Its projection to the original space is linear and splits, giving b(x,y)=k(x)+k(y)+k(x+y). Conversely any such coboundary has zero tetrahedron parity. The kernel consists of linear k (extend by zero at 0), hence the compatible dimension is P_j-j, and every compatible restriction extends to a larger linear space by extending k.

The earlier exact rank-one fiber criterion gives compatibility of A x U iff g|U is compatible and there is a function x on A* with f|A=delta x and h(v,z)=x(v) on A* x U*. This costs E(s,d)=D_d+L_s+P_s(P_d-1) bits. The normalized joint factor for overlap dimensions i,j is 2^K(i,j), with
 K(i,0)=D_i,
 K(i,j)=D_j+L_i+P_i(P_j-1) for j>=1.
Indeed, project the allowed linear assignments for each product onto their shared coordinates: g on shared planes has all compatible labels by extension; if j=0, f on shared planes has dimension P_i-i; if j>=1, shared f,h are parametrized injectively by P_i arbitrary point bits on the common internal subspace. Both projections coincide and have uniform distributions, and all these assignments extend separately to either candidate. Condition on the shared bits; private bits are independent, and conditional probabilities are constant on the allowed projection. The joint probability divided by marginal product is the reciprocal probability of that projection. This gives the exact K, including j=0, where simply using E(i,0) would give the wrong answer.

The compatible-product threshold has the same leading three corners with D_s,D_d,E(s,d) in place of L_s,L_d,C(s,d). The necessity is again Markov. Sufficiency with fixed slack follows from the zero-product result: P_s-s=o(sa), P_d-d=o(dm) under the corresponding D bounds, because D_j grows quadratically in P_j for large j and bounded j is harmless. Also C-E=P_s+P_d-d=o(sa+dm). Thus the zero inequalities hold with half the fixed slack.

## Adaptive edits to independent mixed labels

In the balanced case with strict three-corner slack, let N=[M t]_2, B=P_t^2, R=(2^M-1)^2 and p=2^-C(t,t). For a mixed entry e, let X_e count zero products containing it. Conditioned on h(e)=0, its mean lambda=2pN^2B/R, and two products through e with intersection dimensions i,j>=1 have normalized joint factor 2^[C(i,j)-1]. Quotient by the fixed point line in each factor to bound the overlap probability by K^2 2^[-(i-1)(M-2t+i)-(j-1)(M-2t+j)]. The (1,1) term has zero covariance. For fixed J, terms 3<=i+j<=J contribute 2^[-M+O_J(t)] as C(i,j)=O_J(1); for i+j>J use corner slack to bound terms by K^2 2^[2M-eps M(i+j)/2], choosing J>8/eps. Thus conditional relative variance is 2^[-M+O_eps(t)]. Put D=R^-1 sum_e (X_e/lambda - 1_{h(e)=0})^2, whose expectation has the same bound. Markov gives D<=2^-M/2 with high probability. The global zero-product count is (1-o(1))pN^2 by the previous second moment. Any e0=alpha R edited entries destroy at most sum_{e edited} X_e <=lambda(e0+sqrt(e0 R D)), by Cauchy-Schwarz. Relative loss <=2B(alpha+sqrt(alpha D)). For fixed delta>0, edits of at most (1-delta)R/(2B) leave a positive fraction of zero products, uniformly over adaptive edits of h only. No claim for arbitrary initial mixed tables. The newer bilinear-product theorem addresses a different adaptive correlated class.

The archived executable audit independently verifies compatible ranks from anchored tetrahedra, not just the parametrization. The archived Lean helpers are candidates, not official checked proofs. All conclusions above remain analytic; no prize-root solution or upstream submission.
