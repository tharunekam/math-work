# Generic selected-boundary review and sharp finite-support bound

2026-12-09. Scoped W868 support, not an independent review of the registered original statement and not a Lean receipt.

Reviewed input: `781512a4ecec875cec47fd87c94dbc1c95e9536c`, `research/lefttosolve/Erdos595.erdos_595/w868/GenericSectionOptimization.md`, Git blob `a0db81107e9700d54d993fcc1c7b0ccc34108de6`. Also read SectionRestrictedHomology.md at that commit. The current W868 owner head observed before work was `270a144262c2392cd8d7f6dd050c7defa5d654f9`; its GenericSectionOptimization.md has the same blob. Original selected-boundary construction and generic optimization credited to W868 and the authors cited in its packet.

## Scoped mathematical review

The four requested arguments are sound.

1. Finite rank transfer: a nonzero square minor in a specialized coefficient matrix is the evaluation of a nonzero polynomial over the prime field. The corresponding generic minor is therefore nonzero over the rational function field. Pad the specialized vectors with zero coordinates if its rank is smaller than d. Each finite set of columns has finite row support, so the argument is finite even for an infinite graph. No rational-function evaluation is required.
2. Infinite nullity: choose a basis indexed by a subset I of the specialized columns. Every finite subset of I stays independent generically. Extend I to a generic column basis J. In either system, if H is its chosen column basis, each nonbasis column t gives the kernel vector e_t minus its finite expansion in basis columns; these vectors have distinct unit nonbasis coordinates and form a basis of the kernel. J contains I, so its complement injects into the complement of I. No infinite cardinal subtraction occurs. Deleting a detecting set of faces leaves independent specialized columns and hence independent generic columns.
3. Ordered multiplicity: at an upper edge uv (u<v), a face xuv with x<u contributes its nonzero scalar times s_x, uniquely among the faces at that edge. Other possible minimum labels are distinct vertices below u and the single label u. If at most d labels occur, the independence of their generic sections forces the coefficient at s_x to vanish, contradiction. Thus at least d lower third vertices occur, or d+1 if no minimum-u face occurs.
4. The link at the least support vertex a has a nonzero finitely supported scalar circulation: the common vector s_a factors from the incident spoke equations. At a leaf the nonzero coefficient could not cancel; a finite nonempty graph with no leaf has a cycle. The link is triangle-free in a K4-free host, so its cycle has length at least four. The signs also work in characteristic two.

The cardinal statements use the algebraic direct sum (finite support), not a direct product: a coordinate restriction to a set P has image dimension at most |P|, so a kernel of larger dimension has a nonzero vector vanishing on P. SectionRestrictedHomology's density splitting and arbitrary face-charge descent apply to the identity-transport finite-rank system. Thus the scoped necessary conditions follow, without constructing a Ramsey witness.

## Additional theorem: sharp minimum number of active faces

**Theorem.** Let G be K4-free, totally ordered, with a trivial d-dimensional coefficient system over a field K, d>=1. Suppose every at most d distinct section vectors is independent. Every nonzero finite selected cycle has at least **4(d+1)** nonzero face coordinates. For every d and every characteristic this bound is attained by a generic system on the complete tripartite graph K_{d+1,2,2}.

Proof. Let A be the nonzero support, and u the earliest middle vertex of any face in A. Choose such a face x<u<v. The upper-edge multiplicity result shows that uv has at least d distinct lower third vertices in A, hence there are at least d support vertices below u. Every support vertex below u occurs exclusively as the minimum of each face containing it: occurrence as the middle contradicts the choice of u, while occurrence as the greatest would give an even earlier middle vertex. At any such vertex, all its spoke equations factor through its nonzero section, exactly as in the least-vertex link argument. Its supported link contains a cycle of length at least four; hence at least four faces have that minimum.

Let P consist of the first d-1 support vertices. Pick x0 below u but not in P (there are at least d vertices below u). The sections of P together with s_x0 are independent. Choose a linear functional ell:K^d -> K vanishing on the sections of P and taking s_x0 to 1. For d=1 the set P is empty and this step simply chooses a nonzero functional.

Apply ell rowwise to the selected-boundary equation. Since transport is the identity, the resulting ordinary scalar 2-chain has face coefficient c_xyz ell(s_x) for x<y<z. It is an ordinary cycle and is nonzero, because x0 occurs as a minimum with nonzero c and ell(s_x0)=1. It avoids every face with minimum in P.

Every nonzero finite ordinary scalar 2-cycle in a K4-free graph has at least eight active faces. To prove this, take its least active vertex a and a cycle of length L>=4 in the supported link at a. Each of the L distinct link edges has one active triangle through a and must have a second active triangle not through a to cancel its nonzero coefficient. No triangle avoiding a can contain two distinct edges of the link: those two edges would have three endpoints, all neighbours of a, and together with the third triangle edge would give K4. Thus the L additional faces are distinct and disjoint from the L faces through a, giving >=2L>=8. This proof is valid over all characteristics.

At least 4(d-1) faces of the original support have minimum in P; these are distinct and disjoint from the at least eight active faces of the projected cycle. Thus |A|>=4(d-1)+8=4(d+1).

For sharpness, order the three parts A0, B0, C0 of K_{d+1,2,2} consecutively, with B0={b0,b1}, C0={c0,c1}. Write the first part vertices as a0,...,ad. Their generic sections have a one-dimensional linear dependence sum_i lambda_i s_ai=0, with all lambda_i nonzero (otherwise at most d sections would be dependent). Give face (ai,bj,ck) coefficient (-1)^(j+k) lambda_i. The two terms at an edge ai,bj cancel over k; the two at ai,ck cancel over j; the terms at bj,ck sum to the section dependence times (-1)^(j+k). All other rows are zero. Hence this is a selected cycle with exactly 4(d+1) faces, proving sharpness. This construction remains valid in characteristic two. QED.

Consequently any finite triangle family of fewer than 4(d+1) faces has independent generic selected columns. A family of exactly 4(d+1) faces can already be dependent. The bound is universal for K4-free hosts, not a proof that an arbitrary infinite K4-free graph admits a countable triangle-free edge cover.

## Exact regression

`verify.mjs` checks explicit finite-field versions of the sharpness example. In prime characteristic p>d use s_i=(1,i,...,i^(d-1)) and lambda_i=(-1)^i binom(d,i). Vandermonde minors ensure independence of any d first-part vectors; the finite-difference identity gives the dependence. The regression directly checks every boundary coordinate and every dependence coefficient using integer arithmetic modulo p. The first-part vectors suffice for the exhibited cycle; the universal generic theorem is proved separately above.

Executed an equivalent JavaScript verifier body in the available execution environment (not Node or Lean). For p=17 and 101, all d=1,...,p-1: 116 cases, 21,208 active faces, 21,672 edge rows, 1,400,872 scalar boundary checks, 5,302 nonzero dependence checks, zero failed assertions. See regression.json. No claim that these specializations alone prove the theorem, or that all section vectors outside the first part were assigned in this finite-field regression.

Scope disposition: requested written mathematical review complete, additional sharp support theorem supplied. No root submission, canonical merge, Lean verification, independent statement review or official solution claimed. Owner integration and independent review of the new theorem remain separate obligations.
