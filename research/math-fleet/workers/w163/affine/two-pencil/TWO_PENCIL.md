# Two-pencil transversal coupling and strict conditional entropy loss

Research continuation of ../pencil-entropy/PENCIL_ENTROPY.md. The new result removes the independence assumption between distinct pencils: every two-pencil quotient fiber incurs a uniform, strictly positive loss relative to the product of its four one-pencil completion counts. The gain applies to arbitrary old templates and arbitrary fixed lower-rank block states. It is not a root solution or a claim of external novelty.

## 1. Exact quotient decomposition

Let V=F_2^m, N=2^m, m>=4; normalize graph edges incident to 0 to zero. A block U is a linear 2-space with its three nonbase edge bits. Let B=(N-1)(N-2)/6, p=(N-2)/2. Fix H=span(l,r), where l,r are distinct nonzero directions. Condition on ALL blocks meeting H nontrivially, including H. These are the union of the three pencils of H, so their number p_H=3p-2 (H belongs to all three, and every other such block belongs to exactly one).

Every other U projects injectively to a quotient 2-space Q in V/H. Choose a linear section of Q. The lifts of Q are exactly graphs of linear maps F:Q->H; there are 4^2=16. Their number of fibers is q_H=(B-p_H)/16. This partitions all remaining block variables.

For the pencil direction l, a group is a 3-space W with W∩H=<l> and image Q. The four rank-two blocks of W form a group indexed by the linear map Q->H/<l> induced by F. There are four such groups; each is one local conditional completion problem C_{W,l}(a) from the preceding note. Its three pencil blocks meet H and are already fixed. The four groups partition the sixteen variables. Similarly for r. The natural map H -> H/<l> × H/<r> is an isomorphism, so any l-group and any r-group intersect in exactly one rank-two block. In particular each r-group is a transversal of the four independent l-groups. The third nonzero direction of H yields a third parallel class. The two-pencil relaxation imposing all 14 plane constraints on W with W∩H exactly one of <l>,<r> therefore factors across Q, but within each Q the two sets of local constraints are coupled, not independent.

## 2. Conditional edge marginals and one crossing plane

The executable audit computes, for each of the three canonical (syndrome,pencil) types, every fixed pencil key and each of the 12 nonpencil edge bits, the number of completions with that bit zero or one. As established in the preceding note, GL(3,2) and simultaneous Cayley gauge reduce arbitrary templates and pencils to these types; the gauge only toggles individual bits and permutes coordinates. The exact minimum probability of either bit among all nonempty conditional completion distributions is 254/896=127/448. In particular every such probability is at least a=9/32. All 24,696 positive-key bit/value tests are checked by direct graph enumeration, and the 18,432 bit-zero counts (including zero-count keys) are checked independently by affine-system inclusion-exclusion. For inclusion-exclusion, eliminate the 12 unknown bits from each subset of the 14 forbidden events. On a consistent key, an eliminated bit is either fixed by the residual equations or balanced among the affine solution space; this gives its exact marginal without enumerating completions.

Condition on the lower-rank states. If a row has no completions, the entire fiber is impossible. Otherwise choose independently and uniformly a completion of each of the four l-groups in a fixed fiber. This is the uniform distribution on their product. Fix any r-group W and choose any 2-space U0⊂W containing r. The affine coset P=W\U0 consists of two distinct r-cosets of size two. Label its vertices u0,u1 and v0,v1, with u1=u0+r, v1=v0+r. The within-pair edges have blocks meeting H (they are fixed), since both endpoints span r. The four cross edges belong to four distinct rank-two blocks: modulo H the two cosets are distinct nonzero quotient points, so each cross edge spans Q, and its two lifts uniquely specify F. They lie in the four different l-groups by the transversal property. Consequently these four edge bits are independent and each assigns either value with probability >=a, regardless of the fixed states.

Write x,y for the within-pair bits and A,B,C,D for the cross matrix in row-major order. For all four triangles of P to have the forbidden old sign t(U0), the necessary and sufficient equations are B=A+y+t, C=A+x+t, D=A+x+y (addition in F2). Thus exactly two complementary cross matrices are forbidden. If the probability of the first prescribed bit in position i is z_i∈[a,1-a], the probability of the union of these two assignments is
    product_i z_i + product_i (1-z_i)
    >= 2 product_i sqrt(z_i(1-z_i))
    >= 2 a²(1-a)² = e = 85698/1048576.
This is AM-GM and z_i(1-z_i)>=a(1-a), not an independence assertion between planes or between columns. Alternatively the multi-affine expression has its minimum on the 16 corners, all checked exactly by the audit.

Every globally admissible graph must avoid this single crossing-plane event. Therefore the number of completions in a fiber satisfying both pencil classes is at most
    (1-e) product_{W in the l-class} C_{W,l}(a).
The estimate is strict for every nonempty row product and holds for every lower-rank state. Exchanging l and r gives the same bound with the other class. It does not prove the coupled relaxation is nonempty. We have not assumed any column conditions independent.

## 3. Global entropy consequence

Use the notation of PENCIL_ENTROPY: h=entropy of the uniform normalized fully suppressing family, delta=mean complement-block deviation probability, beta=fraction of nonzero old 3-space syndromes, f(delta)=h_2(delta)+delta log2 6. If the family is empty, the counting bound is trivial. Condition on the p_H lower-rank blocks. For any ordered choice (H,l) of a 2-space and its nonzero direction, choose either other direction for the crossing argument above. The conditional entropy of each fiber is bounded by the logarithm of its coupled completion count. Subadditivity across fibers gives
    h <= H(G_lower) + sum_{W∩H=<l>} E log2 C_{W,l}(a) + q_H log2(1-e).
Here W ranges over linear 3-spaces; for each quotient Q there are four such W. For random H and l, lower-rank blocks occur uniformly and H(G_lower) averages to at most p_H f(delta) by the block entropy bound. The ordered flags (W,l) also occur uniformly: GL(V) is transitive on flags l⊂W and the condition W∩H=<l> is equivariant. There are 4q_H terms for each (H,l), so their average equals (4q_H/7) E_{W,G} log2 J_t(G|W). This uses no averaging over templates, only incidence uniformity. Thus
    h <= p_H f(delta) + (4q_H/7) E log2 J_t + q_H log2(1-e).
Substitute the exact rational deviation inequality J*6^r*28^e' <= 1257^7*5^r*27^e' from the preceding note, where e' is the syndrome indicator and E r=7delta:
    h <= p_H f(delta) + 4q_H[log2 1257 - delta log2(6/5) - (beta/7)log2(28/27)] + q_H log2(1-e).
This holds simultaneously with h<=B f(delta) and delta>=2beta/7. All logs are base two.

For delta<=3/5 the previous bound h<=B(log2 5+1/5) still holds. For delta>=3/5 use f<=log2 7 and omit the nonnegative beta penalty. Hence the finite uniform bound
    h <= max{ B(log2 5+1/5),
              p_H log2 7 + 4q_H[log2 1257 - (3/5)log2(6/5)] + q_H log2(1-e) }.
As N grows, p_H/B->0 and q_H/B->1/16. Divide by 3B. The two asymptotic upper bounds are approximately 0.8406426983 and 0.8422663886, respectively. This strengthens the universal asymptotic entropy deficit to at least 0.1577336113 bits per normalized edge, rather than 0.1551709757. The exact expressions, not rounded decimals, are the theorem. For the unrestricted graph count add N-1 switch bits. The stronger conditional inequality can also be optimized over the exact previous joint table.

## 4. Scope and reproducibility

audit.js contains the direct bit-marginal enumeration, independent inclusion-exclusion and explicit 16-block quotient transversal tests in dimensions 4..7. The local marginal enumeration is computer-verified, not a full Lean proof. The accompanying Lean candidates formalize the two forbidden cross matrices, the coordinate transversal, and corner arithmetic, not the entire count or entropy theorem. Hosted verification is necessary before any kernel claim. No change to old W60 classification, no root proof, no external submission. Standard AM-GM, entropy subadditivity, and binary quotient geometry are used; no external originality claim.

The next mathematical step is to exploit the full 4-by-4 coupling (or all three parallel classes), not multiply column probabilities as if independent. A nonzero per-fiber loss is now proved, but this alone cannot eliminate a specially engineered low-entropy graph or decide the diagonal Ramsey exponent.