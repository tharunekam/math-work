# Information lower bound for deletion-adaptive row codebooks

2026-12-04. This is a written mathematical continuation of UniformCodebookObstruction.md. It treats centers that depend on the deletion, rather than incorrectly applying the fixed-family union bound to adaptive choices. It uses only the exact one-row certificate H_p of size at most B=(k-1)k^d for every full row p.

## 1. A single adaptive center

Let C be a maximum-order (k,k)-avoider on V, |V|=N. Fix 1<=h<=N, d>=0, and choose E uniformly from all h-subsets of V. Choose the certificate H_p for every possible full row p before observing E. The full row space is finite, so all certificates may be fixed simultaneously. Put q=min(1,hB/N); assume q<1 for a nontrivial bound.

Let an arbitrary randomized algorithm output a row center Y (a full row on V), possibly using E and additional randomness. Declare success only when an avoiding extension of C[V\\E] has a row at distance <=d from Y restricted to V\\E. Success implies E intersects H_Y. For any fixed p, the uniform measure of the event A_p={E : E intersects H_p} is at most q by the union bound, irrespective of the algorithm.

Write U for uniform deletion law and D_2 for KL divergence with base-2 logarithms. If the algorithm always succeeds, its conditional distribution of E given Y=p is supported on A_p. For any probability distribution Q supported on A, D_2(Q||U)=D_2(Q||U(.|A))+log2(1/U(A)) >= log2(1/U(A)). Thus

    I(E;Y) = sum_p Pr(Y=p) D_2(Law(E|Y=p)||U)
           >= log2(1/q).                                  (40)

This is mutual information, not merely the entropy of the output. Independent random bits cannot substitute for the required dependence on E. For a deterministic successful algorithm the stronger elementary pointwise conclusion Pr(Y=p)<=q also follows, so its output min-entropy is >=log2(1/q).

## 2. Multiple centers and certificate packing

Now let Y be a finite ordered tuple of centers (a random variable on a finite set; fix any finite upper bound on tuple length). Define nu(Y) as the maximum number of pairwise disjoint certificates among its components, with nu=0 for the empty tuple. Success means that every selected center has some feasible row within distance d; those rows need not be independent or distinct. Choose a maximum disjoint subfamily deterministically for each fixed tuple y.

Under independent uniform E and fixed y, the probability that E hits all certificates of y is at most

    prod_(i=1..nu(y)) |H_i| * (h)_{nu(y)} / (N)_{nu(y)}
      <= (hB/N)^{nu(y)}.                                  (41)

Proof: the selected certificates are disjoint; choose one hit in each (at most the product of cardinalities choices). Each such tuple consists of distinct vertices and is included in the uniform h-subset with probability (h)_r/(N)_r. This is zero for r>h; for r<=h each factor (h-j)/(N-j)<=h/N. No independence of hit events is assumed. If a certificate is empty, success is impossible, consistent with the proof. For q<1 the bound is q^{nu(y)}.

Consequently an always-successful algorithm obeys

    I(E;Y) >= E[nu(Y)] log2(1/q).                          (42)

For partial success with event S, condition on Y=y and put s_y=Pr(S|Y=y). Let A_y be the hit-all event. The success event implies A_y, but need not equal it. Use data processing of KL under the indicator of A_y. If t_y=Pr(A_y|Y=y), then t_y>=s_y and

    D_2(Law(E|Y=y)||U)
      >= t_y log2(1/U(A_y)) - H_2(t_y)
      >= s_y nu(y) log2(1/q) - 1,

where H_2 is the binary entropy, bounded by 1. The endpoints U(A_y)=0 or 1 are handled by the usual zero-probability conventions; for U(A_y)=0 the conditional probability of A_y is zero as well. Average over y to obtain

    I(E;Y) >= E[1_S nu(Y)] log2(1/q) - 1.                  (43)

The proof works with any randomized adaptation to E, so unlike the fixed-codebook theorem it does not assume the chosen centers are independent of deletion. The crucial limitation is the matching number nu, not the number of centers.

## 3. Quantitative implication at separated scales

On the full-scale limsup sequence, h=R(ceil(.95k))-1, d=floor(k/(200 log2 k)), and L=limsup log2 R(k,k)/k >=1/2. By UniformCodebookObstruction.md, log2 B<=.005k+o(k), log2 N=(L+o(1))k, and log2 h<=(.95L+o(1))k. Hence

    log2(1/q) >= (.05L-.005-o(1))k >= (.02-o(1))k.

An adaptive feasible center therefore requires linearly many bits of deletion information; a tuple of centers requires this much per expected disjoint certificate in (42). Merely increasing the number of independent random samples cannot remove the requirement.

## 4. Sharp limitation and next obstruction

The one-row bound is sharp as an abstract certificate model: take B=1, one center indexed by each v in V with H_v={v}, and let Y be a uniformly chosen element of E. Then Y is uniform on V, H(Y|E)=log2 h, and I(E;Y)=log2(N/h), attaining (40). This is a probability model, not a claim that arbitrary singleton certificates occur in actual Ramsey graphs.

Also I(E;Y)<=H(E)=log2 binom(N,h); on separated scales this upper bound is of order h log2(N/h), so (42) alone does not force the number of disjoint certificates to be o(h). Certificates of genuinely far rows could share many vertices, making nu much smaller than the number of rows. The actual missing combinatorial input is a lower bound on nu or another weighted packing/hitting invariant for jointly feasible far-row centers in an extremal Ramsey graph, sufficiently strong to yield a separated-scale growth contradiction. No such bound has been proved here. This route neither proves convergence nor determines the answer.

Verification: written entropy and finite counting proofs only, not Lean-verified. The new graph-specific codebook witness draft is under the existing pinned verification workflow; its abstract family support prerequisite was verified in run 47393423337, all five audits permitted axioms only.

## 5. Hamming distance alone cannot give the required certificate packing

There is an exact obstruction in actual critical graphs, not merely an abstract arbitrary-set model. Fix any full center p and one of its valid radius-d certificates H of size at most B. The construction gives, for every flip set F of size <=d, a monochromatic extension witness whose entire old-vertex support is in H. If another full center p' agrees with p on H, the SAME certificate and the SAME witness (for each F) are valid for p', because the witness sees only the bits in H, and flipping the same F preserves agreement there. Thus a single certificate works simultaneously for an entire subcube of dimension at least N-B.

In particular, even very large Hamming separation among centers does not force their support certificates to be disjoint. To make this quantitative on the separated-scale sequence (where B=o(N)), let r=floor(N/4). A Hamming ball of radius r has at most 2^(H_2(1/4)N) elements: for t=1/3, sum_(j<=r) binom(N,j) <= t^(-r)(1+t)^N <= 2^(H_2(1/4)N). From the subcube remove all radius-r balls about the N old full row patterns (extend each original row to its self-coordinate by any fixed bit). The number left is at least 2^(N-B)-N*2^(H_2(1/4)N) = 2^(N-o(N)). Greedily pick one point and remove its radius-r ball until exhausted. This yields at least

    2^((1-H_2(1/4)-o(1))N)

centers of pairwise distance >r and distance >r from all old rows, with the same valid H certificate. Since h=o(N), restricting to any h-deletion preserves distance at least r-h=Omega(N), also from the old rows restricted to the retained set (up to the irrelevant self-coordinate for retained anchors).

This does NOT show that any of the centers are feasible after a particular deletion. In fact all are forbidden when E misses H. It shows precisely why pairwise distance or distance from old patterns, without an additional joint-feasibility hypothesis, cannot force a packing of disjoint certificates. Choosing the same valid H for this entire family gives packing number one in (42). One needs a theorem that uses the actual existence of many jointly avoiding rows and controls their witness families despite this overlap phenomenon. The parent remains unresolved.

Compiler follow-up: run 47394117135 returned all three CodebookGraph axiom audits with only the standard allowed axioms, but the warning-as-error gate failed on an unused Fintype section parameter in flip_agrees_on_support. The revised draft scopes Fintype only to the subsequent actual Ramsey graph theorems, preserving the warning gate; no linter suppression is used. Await a fresh successful receipt before promotion.
