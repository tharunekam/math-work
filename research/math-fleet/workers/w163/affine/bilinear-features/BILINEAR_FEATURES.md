# Bilinear-feature graph lifts and arbitrary local targets

Continuation of ../cayley-resilience/CAYLEY_RESILIENCE.md. This is an analytic obstruction to a new restricted class of graph lifts, not a solution of Erdős 161(i). All vector spaces and bits below are over F2. Write N=2^m, q=2^d, L=(q-1)(q-2)/6, M=(N-1)(N-2)/6, d>=3. Assume Lambda=m-2d-(L-1)/(d-2)>=5 as in ../robust-random-flat/ROBUST_RANDOM_FLAT.md. The old direction-plane labels t are independent fair bits.

## 1. Janson with different target patterns on different directions

For a deterministic family P of d-spaces of Gaussian density rho>0, allow an arbitrary target tau_H on the L lines of each H in P. These targets need not agree on overlaps and need not individually be coboundaries. Then

    Pr(no H in P matches its target) <= exp(-rho M/(8 L^2)).       (1)

Proof: introduce two independent fair Bernoulli literals X_(e,0), X_(e,1) for each line e in place of the original exclusive pair (1[t(e)=0],1[t(e)=1]). The no-match probability can only increase in this replacement, one line at a time. Condition on all other lines, which are independent of this pair. If an event not using e is already satisfied, the conditional failure probability is zero in both models. Otherwise let a_b indicate that some event requiring literal b on e has all its other literals satisfied. When neither a_b is true failure has probability 1 in both models; when exactly one is true it has probability 1/2 in both; when both are true it is 0 in the exclusive model and 1/4 in the independent model. This proves the comparison without assuming positive dependence of the original match events.

In the independent-literal model the events are monotone cylinder events with probability 2^(-L). Two directions meeting in h dimensions have at most L(h) shared literal variables, even if their targets conflict. Their joint probability is at most 2^(-2L+L(h)); disjoint literal-variable sets are independent. Thus the same Gaussian overlap bound and Janson proof as in the cited preceding note give (1).

Corollary: for any deterministic graph g on V, let P(g) consist of the directions with some coset whose graph is switched Cayley on that coset. Pick one such coset and its direction-indexed Cayley function canonically for each H (no global consistency is required). Matching the corresponding triangle-label coboundary makes the (d+1)-flat with those two old halves compatible, by the preceding Cayley lift proof. For any family of at most 2^C graphs all having density P(g)>=rho, even an adaptively chosen graph from the family fails avoidance with probability >=1-2^C exp(-rho M/(8L^2)). The count C may describe graphs modulo switching. This does not cover all graphs: neither a useful general lower bound on P(g) at the desired scale nor a small cover of arbitrary graphs has been shown.

## 2. Arbitrary nonlinear functions of alternating bilinear features

Fix r>=0 and allow arbitrary alternating bilinear forms B_1,...,B_r on V and arbitrary Boolean functions F(v,z), v nonzero, z in F2^r. Consider the switched graph

    g(x,y)=F(x+y,(B_i(x,y))_i)+u(x)+u(y), x!=y.

Both the forms and the entire table F, as well as u, may depend adversarially on t. Alternating forms are symmetric in characteristic two, so this is an undirected graph. No polynomial-degree or adjacency-rank bound is imposed. We only need to union over the slice f(v)=F(v,0), not the other 2^r-1 slices.

Assume m >= (r+1)(d-1)+2. Let P_B be the family of d-spaces simultaneously totally isotropic for every B_i. Its Gaussian density is at least

    rho0=2^(-r binom(d,2)-1).                                    (2)

Indeed, having chosen an independent isotropic j-tuple, the next vector must lie in the intersection of at most rj homogeneous linear kernels, which has at least 2^(m-rj) elements and contains the existing j-space. Among independent extensions the conditional good probability is at least

    (2^(m-rj)-2^j)/(2^m-2^j)
      >= 2^(-rj)(1-2^((r+1)j-m)).

Multiply for j=0,...,d-1. The product of the bracket factors is >=1-sum_j 2^((r+1)j-m) >=1/2, since the largest term is <=1/4 and the reversed geometric ratio <=1/2. All d-spaces have equally many ordered bases, so (2) follows. No independence of the forms is needed.

For H in P_B, restriction of g to H is switched Cayley with function f. If t matches tau_f on H, the lift has compatible (d+1)-flat H times F2. Thus by (1), or its globally consistent special case,

    Pr(some graph of this class avoids)
      <= 2^(r binom(m,2)+N) exp(-rho0 M/(8L^2)).                   (3)

There are at most 2^(r binom(m,2)) ordered tuples of alternating forms because their strictly upper triangular matrix entries determine them. The number of slices f is at most 2^(N-1); all other values of F and all vertex potentials are free without further union cost. For fixed delta>0, at any fixed relative margin above m~4^d/(6d), (3) tends to zero whenever r binom(d,2) <=(1-delta)m and the displayed dimension hypotheses hold (they hold automatically for large d). This permits r growing on the order of m/d^2.

## 3. Uniform adaptive edge edits

There is an explicit edit budget for the same class. For each isotropic H, define W_H={s:B_i(s,v)=0 for all i and v in H}. Its codimension is <=rd and H<=W_H. For s in W_H and a,b in H,

    B_i(s+a,s+b)=B_i(s,a+b)+B_i(a,b)=0.

Hence each of the at least N/(q 2^(rd)) cosets in W_H/H has exactly the same switched Cayley target f. This is why the arbitrary unused slices of F still need not be counted.

Let w_v count the edited unordered edges of difference v, 0<=w_v<=N/2, and e(H)=sum_{v in H nonzero} w_v. If e(H)<N/(q 2^(rd)), at least one of these cosets is unedited: each such edited edge touches at most one eligible coset. Across all H, the mean e(H) equals ((q-1)/(N-1)) sum_v w_v. If

    sum_v w_v <= (rho0/2) N(N-1)/(q(q-1)2^(rd)),                 (4)

Markov shows that the Gaussian density of directions in P_B with e(H)<N/(q 2^(rd)) is >=rho0/2. This family is determined solely by B and the difference-count profile, not the locations of edits. There are at most (N/2+1)^(N-1)<=2^(mN) profiles. The same target Janson bound and union bound now give

    Pr(some adaptively edited graph of this class avoids)
      <= 2^(r binom(m,2)+(m+1)N) exp(-rho0 M/(16L^2)).             (5)

The lifted witness uses lower H and upper s+H; its image sums are in that clean coset. Matching t to tau_f cancels 3+1 tetrahedra; opposite grid edges cancel 2+2 tetrahedra, as in CAYLEY_RESILIENCE.md. This proof allows arbitrary adaptive edit positions, but not an arbitrary graph at a large distance from the feature class.

### Nondegenerate single-form improvement

For r=1 and nondegenerate alternating B, the common isotropic family P_B is invariant under the symplectic group, which acts transitively on nonzero vectors (extend any nonzero vector to a symplectic basis). Hence conditional on H in P_B, each nonzero vector belongs to H with probability exactly (q-1)/(N-1), by double counting. Also W_H has exactly dimension m-d. For any fixed 0<epsilon<1, replace (4) by

    sum_v w_v <= (1-epsilon) N(N-1)/(q^2(q-1)).

Then the fraction of H in P_B with a clean eligible coset is at least epsilon, and the exponent in (5) can be replaced by -epsilon*rho0*M/(8L^2). This removes the exponentially small rho0 factor from the edit budget, though the extra factor q remains from requiring an orthogonal shift. It uses transitivity only for the single nondegenerate form and makes no such claim for arbitrary tuples of forms.

## 4. The class contains graphs a constant distance from every switched Cayley graph

For even m take a nondegenerate alternating form B, and a direction function a:V nonzero->F2. Set g(x,y)=a(x+y) B(x,y), an instance of r=1. For independent u,v and anchor x, its graph triangle parity is

    a(u+v)B(u,v)
      + (a(u)+a(u+v))B(x,u)
      + (a(v)+a(u+v))B(x,v).

If a is not constant on the three nonzero members of the direction line, the x-dependent linear functional is nonzero by nondegeneracy and independence of u,v. Hence exactly half the translates of this triangle disagree with ANY translation-invariant triangle sign for that line, including the sign of any switched Cayley graph. This is independent of the vertex potential.

With fair independent a, the expected fraction of nonconstant lines is 3/4, so some a achieves at least 3/4. The resulting g has triangle-parity distance >=3/8 from every switched Cayley graph: uniform triangles correspond to uniform direction and uniform translation (each line gives four triangles in each affine plane). Each changed graph edge affects at most N-2 triangles, so the fraction of disagreeing triangle parities is at most three times the fraction of edited edges. Thus g has edge distance >=1/8 from every switched Cayley graph, far beyond the previous O(1/q^2) full-domain edit radius. This proves the new theorem is not merely a sparse-error version of the global Cayley theorem. It does not assert that these examples avoid every previously considered local class.

## 5. Scope

A successful adaptive lift of a typical random old template cannot have an alternating-bilinear feature representation of the above size, even with the edit budget (4). The arbitrary-local-target inequality also removes a previous global-consistency requirement when seeking a graph-class cover. The remaining challenge is arbitrary graphs whose good direction family is too sparse or whose representation complexity is too large, or exceptional nonrandom old templates. No unrestricted Ramsey upper bound, dimension-raising construction, official root checker, or new-credit submission. The Gaussian incidence and Janson inequality are standard; the literal comparison and application above are internal research deductions, not a claim of external priority. Preserve W99 exclusions and separate W72 receipts.
