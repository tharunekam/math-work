# Translated additive deletions and nonlinear subfield intersection rigidity

2026-12-05 UTC, generation 9. Paper proofs and exact finite checks; not a root proof or a new Lean certificate. These restrictions apply to polarity-host deletion constructions, not unrestricted C4-free graphs.

## 1. Arbitrary translated binary additive cosets

Use the full binary polarity host P of generations 4 and 6, order q^2+q+1, q=2^m>=4. Its affine nonzero vertices are F_q^2 minus zero with adjacency det(u,v)=1; every nonzero affine vertex has one absolute neighbor (its direction). The zero point p0 is adjacent to all q+1 absolute points; those absolute points form an independent set. Nonabsolute and absolute degrees are q+1 and q respectively.

Delete B=t0+W, a coset of an arbitrary binary additive subspace W with t0 not in W, together with a absolute points A and optionally p0 (indicator t in {0,1}). Put w=|W|=|B|. Assume the retained graph H has N=q^2-1 and minimum degree at least q-C for an integer C>=1. Then a+w+t=q+2, and w<=q since w is a power of two and q+2<2q.

**Theorem.** All such feasible translated coset deletions satisfy
    2 e_P(B) <= (C+2)w,
    e(H)-qN/2 <= (C+2)q/2.
At C=1 the stronger conclusion is
    e(H)-qN/2 < 0.
In particular an arbitrary translation of the generation-6 additive model cannot realize even the q-regular baseline at loss one. This differs from unshifted additive subspaces with the origin removed, which include the positive-surplus subfield examples.

### Proof: directional kernel and a new one-heavy-direction restriction

For each F_q-direction L let r_L=|W intersect L| and b_L=|B intersect L|. Since the intersection of a coset with a linear subspace is empty or a coset of their intersection, b_L is zero or r_L. Choose u nonzero in L. For v=lambda*u, lambda nonzero, the neighbors of v in B solve det(u,x)=lambda^(-1). The image det(u,B) is an additive coset of size w/r_L, and each occupied value has exactly r_L preimages. The set of eligible lambda values therefore has cardinality w/r_L or w/r_L-1 according as zero is absent or present from the image. This is true for every direction, regardless of where B lies. No self-neighbor occurs because det(v,v)=0.

Call L heavy when r_L>C+1. A retained affine v with an eligible lambda would lose more than C+1 neighbors, exceeding its permitted loss even before counting an absolute deletion. Hence every eligible v on a heavy direction belongs to B. If the eligible set is nonempty, b_L=r_L and w/r_L-1<=r_L. Since r_L and w are powers of two, r_L>=2 implies r_L^2>=w: otherwise w/r_L>=2r_L and 2r_L-1>r_L. In the exceptional case the eligible set is empty, w/r_L=1 and det(u,B)={0}, so B lies on L, b_L=r_L=w, and again r_L^2>=w.

There cannot be two distinct heavy directions. Suppose there were L1,L2. Their W-intersections are binary subspaces with trivial intersection, so r_L1*r_L2<=w. As each is at least sqrt(w), equality holds and W is their direct sum. Express W=S*u1+T*u2 with F_q-independent u1,u2, S,T binary additive subspaces. Because B meets both directions, t0 belongs to both W+L1 and W+L2. But these spaces are F_q*u1+T*u2 and S*u1+F_q*u2, whose intersection is exactly W. This contradicts t0 not in W. This is a stronger directional restriction than in the untranslated case, where many heavy directions may form a subfield plane.

Every B vertex on a nonheavy direction has at most C+1 internal neighbors. On the unique possible heavy direction the total internal degree is at most r_L*(w/r_L)=w, from the eligible-multiplier count. Thus 2e_P(B)<=(C+1)w+w. As in generation 6, with b_A=sum_(L in A)b_L, exact edge deletion gives
    e(H)-qN/2 = (1+t)a+b_A+e_P(B)-2(q+1).
For t=1 this is e_P(B)+b_A-2w<=e_P(B)-w, and for t=0 it is e_P(B)+b_A-w-q<=e_P(B)-q. In particular the stated general upper bound holds (indeed these stronger expressions can be retained).

### Exact loss-one obstruction

Now C=1. Any represented direction with r_L>=2 has b_L=r_L>=2, so its absolute point must be deleted: otherwise it loses at least two B-neighbors despite its allowed loss one. A retained affine vertex on that direction with an eligible multiplier would lose r_L B-neighbors and its absolute neighbor, at least three, exceeding its allowed loss two. Again every eligible multiplier lies in B, which forces r_L^2>=w (including the empty-image case above). The same direct-sum argument proves that at most one represented direction has r_L>=2.

All B vertices outside this unique possible ray have internal degree at most one. There are no edges within a ray (all determinants zero), so every internal edge is incident to at least one light vertex. If there is a heavy represented ray, e_P(B)<=w-r_L<w. Otherwise e_P(B)<=w/2<w (B is nonempty). The exact surplus formulas above imply strict negativity in either pole choice, since w<=q. This proves the loss-one claim for every translate and every possible absolute deletion set, without sampling or a subfield hypothesis.

## 2. An arbitrary deletion-set intersection theorem

The following elementary but global observation permits nonlinear deletion subsets. Let P be ANY C4-free simple host and H=P-D, where every retained vertex loses at most L neighbors to D. Let U induce a subgraph of minimum degree at least s, with s-L>=2. Then either U is wholly deleted or
    |D intersect U| <= |U| - (s-L)(s-L-1) - 1.                 (1)
Indeed if T=U-D is nonempty, its induced graph has minimum degree at least s-L: for each v in T, the loss from U is at most its total loss to D. The two-path endpoint count at any v gives |T|-1 >= (s-L)(s-L-1), since its neighbors have at least s-L-1 other neighbors each, and these endpoint sets are disjoint. This proves (1). In particular an embedded near-square high-minimum-degree graph cannot be mostly but not wholly deleted with bounded per-retained-vertex loss. No assumption on the shape of D is made.

### Application to self-polar Baer subplanes and binary affine subfield planes

Take q=s^2 with s a proper subfield order. For a feasible arbitrary deletion D of q+2 vertices from the full binary polarity graph as in section 1, every retained vertex loses at most C+1 neighbors. Any self-polar projective subplane U of order s (the polarity restricts to a polarity on U) has |U|=s^2+s+1, and minimum internal degree at least s. It cannot be wholly deleted because |D|=s^2+2<|U| for s>=2. Thus for s>=C+3,
    |D intersect U| <= (2C+4)s - (C+1)(C+2).
In particular no nonlinear deletion set of size q+2 can retain a positive-density intersection with any such Baer subplane in the limit s->infinity at fixed loss. This bound does not assume that D is contained in U, additive, or itself geometric.

For the stronger affine-specific form, let U=M(K^2 minus zero) for K=F_s contained in F_q, with M an invertible F_q-linear map and det(M) in K*. Every point of U has exactly s neighbors in U, since det(Mu,Mv)=det(M)det(u,v) and a nonzero K-linear functional has s preimages of every prescribed nonzero value. Also |U|=s^2-1, with s+1 represented directions each containing s-1 of its vertices. If U were wholly deleted, every one of those s+1 absolute points would have to be deleted as well (s-1>C), while only 3 deletion slots remain beyond U at q=s^2. For s>=C+3 this is impossible. Applying (1) with L=C+1 therefore gives the sharper bound
    |D intersect U| <= s^2-2-(s-C-1)(s-C-2)
                     = (2C+3)s-(C+1)(C+2)-2.                (2)
This holds even if D also contains arbitrary affine points outside U.

In particular if all deleted nonzero affine points B are an ARBITRARY subset of this U, not necessarily a subspace or a coset, the ordinary C4-free edge count gives e_P(B)<=b(1+sqrt(4b-3))/4 for b=|B|>=1, and e_P(B)=0 if b=0. Formula (2) shows e_P(B)=O_C(s^(3/2))=O_C(q^(3/4)) at square extensions q=s^2, and the exact surplus formula in section 1 gives the same upper bound on e(H)-qN/2. At extensions q=s^m with m>=3, the trivial bound e_P(B)<=s(s^2-1)/2<=q/2 already holds. Thus no arbitrary nonlinear subset of a single symplectic proper subfield plane can yield superlinear surplus for fixed C. At quadratic extensions the bound is even sublinear; trying to bypass the direction budget by partially deleting the Baer subplane fails by the internal minimum-degree constraint.

## 3. Verification and limitations

The accompanying standard-library Python program computes finite-field multiplication directly and for each B enumerates actual determinant-neighbor losses at every affine point. It tests both pole choices, and all C in {1,2,3,4}; feasibility over absolute deletion sets is decided exactly by mandatory/optional direction membership, and maximum b_A is selected among feasible choices. Thus the translated-coset claims are checked independently of the directional kernel proof. The nonlinear test uses arbitrary sampled subsets of coordinate subfield planes, including the full and empty sets, and checks both the exact cardinality bound and surviving internal minimum degree when its hypothesis holds.

Translated cases: 225 and 21546 cosets exhaustively at q=4,8, and 559 and 893 deterministic sampled cosets at q=16,64. There are 90417 feasible coset/loss/pole instances in total, including 8430 at C=1; these are not distinct labeled graphs. Nonlinear cases: 44 and 188 sampled subsets at q=16,64, 263 feasible loss/pole instances, of which 145 satisfy the nontrivial bound hypotheses. All assertions passed. The local source SHA256 is 7f2f81832123ec327deb6cd33aef1327cae0282fd71b0c3689606e93a7508e98 and stdout SHA256 is 97fdc9266e945bba0b95395b35999318b45cd1db6e23085601caf149f88ddd5f. Reproduce: python3 experiments/check_translated_and_nonlinear_deletions.py > /tmp/translated.json; compare with experiments/translated_and_nonlinear_deletion_checks.json. These finite checks are supplementary evidence, not a proof for all sizes.

The general extremizer question and independent all-orders construction remain open. Neither a general nonlinear deletion set spread across the ambient geometry, nor a non-geometric graph, is excluded. The generation-5 unrestricted O(q^(3/2)) edge surplus upper bound remains unchanged. This result is an obstruction to two broader construction subclasses, not a root resolution. No local Lean runtime or separately prompted external reviewer was available; the existing 73 checked declarations are unchanged. No claim of comprehensive literature priority, official checker acceptance, or upstream publication.
