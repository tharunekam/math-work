# Witness-core anchoring: a correlated-pattern obstruction at separated scales

2026-12-04. Written mathematical proof, not the full limit theorem. Input 2a2d94e4c619ea2bb6868a71554ce40d33cdf93f. This strengthens the uniform independent duplicate-index obstruction: the new bound permits arbitrary inter-new-vertex coloring, arbitrary correlations, and even distinct edited rows as long as a pair of fixed surviving witness cores is respected.

## 1. Deterministic anchor theorem

Let C be an actual maximum-order (k,k)-avoider, k>=3, N=R(k,k)-1. By the verified critical-cover/cloning theorem, for each vertex v fix one red (k-1)-clique and one blue (k-1)-clique containing v. Remove v from each and call the resulting disjoint (k-2)-sets S_v and T_v; their disjointness follows from the opposite colors of their edges to v. These witnesses are fixed BEFORE any deletion. Delete E of h vertices, retain G=C[V\E]. Set a_v=|S_v intersect E|, b_v=|T_v intersect E|, t_v=a_v+b_v, for v in E.

A new vertex is anchored to v if it joins every vertex of S_v\E in red and every vertex of T_v\E in blue. It need not have the same full retained-neighbor pattern as v. In any extension of G that avoids monochromatic K_k, assign each anchored new vertex to ONE anchor v in E; all other vertices are unanchored. For each anchor v, every red clique of its fiber can be joined to S_v\E and every blue clique to T_v\E. Since the old cores have sizes k-2-a_v and k-2-b_v, the fiber has red clique cap at most 1+a_v, blue cap at most 1+b_v. By exact finite Ramsey attainment/threshold,

    |fiber(v)| <= W(1+a_v,1+b_v)
                 = R(2+a_v,2+b_v)-1.                   (24)

Therefore the total number of anchored new vertices, regardless of all inter-fiber edges or all disagreements off these cores, is at most

    A(E) = sum_(v in E) W(1+a_v,1+b_v).                 (25)

This applies also when the retained graph and new vertices are merely a hypothetical extension; no assumption of identical rows within a fiber. The original deleted vertices are all anchored to themselves, hence A(E)>=h.

A sharper deterministic bound for reusing complete old patterns: group the h deleted rows by their distinct restrictions P on retained G; define u(P)=k-1-omega_R(G[P]), v(P)=k-1-omega_B(G[complement P]). Every extension reusing only such rows, with arbitrary internal graph on each row class and arbitrary edges between classes, has at most

    D(E) = sum_(distinct original restricted patterns P) W(u(P),v(P))

new vertices. In fact the original class sizes sum to h and each is bounded by its W, so D(E)>=h. For each P choose a single representative v in E, then u(P)<=1+a_v, v(P)<=1+b_v by the surviving witness cliques. Thus h<=D(E)<=A(E). This is an aggregate capacity bound, not just a duplicate-index first moment; correlations and recoloring between classes do not invalidate it. For a proposed extension using novel patterns as well, the bounds apply to the induced subgraph of its reused or anchored vertices alone.

## 2. Exact random-deletion mean bound

For positive u,v, the elementary Ramsey upper bound gives W(u,v)+1<=binom(u+v,u)<=2^(u+v-1). The latter inequality follows by toggling one fixed element: the family of u-subsets injects into its complement among all subsets. Consequently

    W(1+a_v,1+b_v)-1 <= 2*(2^t_v-1).

Take E uniformly among h-subsets of V(C), 1<=h<=N. Conditional on v in E, the remaining sample has h-1 elements from N-1, and the fixed combined core has d=2(k-2) elements. Let q=(h-1)/(N-1). Expanding 2^t as the number of subsets of the selected core gives

    E[2^t_v | v in E] = sum_(ell=0..d) binom(d,ell)*(h-1)_ell/(N-1)_ell
                      <= (1+q)^d.

Terms with ell>h-1 vanish. Each factor (h-1-i)/(N-1-i)<=q for ell<=h-1. Since P(v in E)=h/N, linearity now gives the exact universal upper bound

    0 <= E[D(E)-h] <= E[A(E)-h]
                  <= 2h*((1+q)^(2(k-2))-1).             (26)

No independence among different deleted vertices or their witnesses is needed. If kh/N ->0, the upper bound is O(k h^2/N)=o(h). By Markov, with probability 1-o(1), D(E)-h<=A(E)-h=o(h) (e.g. use a square-root relative threshold when the bound is positive). If kh^2/N ->0, with probability 1-o(1) both equal h exactly, by integrality. Thus, for typical separated-scale deletions, arbitrary correlations of existing rows, or their arbitrary edits outside a designated surviving red/blue core, cannot yield a FIXED POSITIVE RELATIVE amplification. This is a restriction on the proposed construction, not a proof that no +1 extension could exist from these estimates alone.

In particular, any candidate construction attempting to exceed h by epsilon*h new vertices would need at least (epsilon-o(1))*h genuinely unanchored vertices. Every such row fails at least one of the two surviving cores for every possible v in E. This identifies a precise necessary new source of patterns rather than only the collision floor for independent sampling.

## 3. Uniform bound on individual reused rows along the full-scale limsup

Let L=limsup log_2 R(k,k)/k, L>=1/2. Choose k along a subsequence attaining L; set m=ceil(.95k), h=R(m,m)-1. Then h<=2^((.95L+o(1))*k), N=2^((L+o(1))*k), q<=2^((-.05L+o(1))*k); so kh/N->0. Conditional on v in E, by a union bound over the d fixed core vertices,

    P(t_v>=20 | v in E) <= binom(2(k-2),20)*q^20.

Thus the probability of ANY v in E with t_v>=20 is at most
    h*binom(2(k-2),20)*q^20 <= 2^((-.05L+o(1))*k) ->0.
With probability 1-o(1), ALL reused original row classes have u+v<=21 and weight <=2^20-1 (indeed <=binom(21,10)-1). This excludes macroscopic inner blocks using old rows for typical deletions without assuming the no-macroscopic-block alternative of the preceding concentration theorem. The same bound holds for each anchor fiber, not just a class of identical full patterns. This is the k-limsup sequence, NOT the deletion-limsup sequence from the earlier refinement.

For any new pattern Q and any old row P_v, let d_v(Q) be the number of retained vertices on which their labels differ (Hamming distance). At most t_v+d_v(Q) combined witness vertices are lost to deletion or label changes. Hence u(Q)+v(Q)<=2+t_v+d_v(Q), and

    W(u(Q),v(Q))+1 <= 2^(1+t_v+d_v(Q)).                  (27)

In the above high-probability event, any pattern supporting a block of size M has d_v(Q)>=log_2(M+1)-20 from EVERY original row. Thus a macroscopic asymmetric block at this scale requires linear-in-k Hamming distance from all reused rows, not just reweighting or o(k) edits. A row can be unanchored even with one edit; (27) does not exclude an aggregate of many such distinct bounded-capacity rows.

## 4. Exhaustive finite check, remaining gap

The accompanying executable JS test enumerates all 131071 nonempty deletion sets of Paley17, the known critical (4,4)-avoider, and evaluates D(E), A(E), and the witness inequalities using the exact small Ramsey table. For every 1<=h<=5 (9401 deletion sets), D(E)=h: no extension preserving only these full row classes can improve the deletion budget even at the level of aggregate independent capacities. At h=6, 272 of 12376 sets have D(E)-h=1, illustrating that exact equality is not automatic at larger h and that positive headroom is NOT an actual extension construction. All cases satisfy D(E)<=A(E) and the mean bound (26). See AnchorCore.test.json.

The next substantive route is to estimate or construct the genuinely unanchored feasible rows, particularly rows obtained by editing the designated witnesses while maintaining the full (k-1)-clique forbidden-assignment constraints; or to construct a macroscopic pattern at distance Omega(k) from every old row. No result here gives the required strict +1 gain or a cross-scale diagonal lower relation. Neither the limit value nor its existence is established.

## 5. Verification

All 17 earlier source SHA-256 values were recomputed from the exact input bytes and matched STATE; the 14 original source/receipt blob pairs matched the immutable inventory, and the exact key receipts were read. Hosted run 47360830777 passed Support, SpliceCovariance, VertexPatternReplacement, PatternCapacity and TemplateMass with 28 actual axiom audits and no Lean warnings/errors; TemplateMass is promoted byte-for-byte. The new AnchorCore draft formalizes the fixed-clique loss and deterministic fiber bounds (24),(25); the probabilistic and asymptotic derivations are written mathematics. The draft is not kernel verified yet. No independent subagent capability is available in this session. No official parent check or upstream filing.
