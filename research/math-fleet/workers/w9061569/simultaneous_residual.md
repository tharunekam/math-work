# G20: simultaneous residual pairing and stability

## Universal simultaneous obstruction

For adjacency A, degree vector g, and P=A², choose integer w_i and q_i with g^T w_i=N q_i. Let z_i=A w_i-q_i 1, F_ij=w_i^T P w_j-N q_i q_j=z_i^T z_j. Every z_i has integral entries and sum zero. If F_ii=2 then z_i=e_a-e_b. Orthogonal energy-two residuals have disjoint supports (one shared endpoint gives ±1, two shared endpoints ±2). Three pairwise orthogonal energy-two residuals cannot each have nonzero dot product with a fourth energy-two residual: they would need three distinct endpoints of a two-element support. Thus the centered Gram F cannot contain the corresponding four-column star. This is valid even for irregular hosts; C4-freeness provides the prescribed Gram P=diag(g-1)+J-L.

## Exact partition pairing, stronger than the star obstruction

Let G be a simple k-regular graph, X the indicator matrix of a partition S_i, h_i=|S_i|, and every q_i=k h_i/N integral. Set Z=AX-1 q^T, F=Z^T Z=X^T P X-N q q^T, Q=X^T Z=X^T A X-(k/N)hh^T. Z has zero row and column sums, Q is symmetric, and Q_ii=2e_G(S_i)-q_i h_i. Call i mandatory when q_i h_i is odd, let r count mandatory cells, and define B=tr F-2r. Each mandatory cell and column contains a nonzero residual because Q_ii is odd. Nonzero integral zero-sum vectors have even energy at least 2. Hence B is a nonnegative even integer.

If B=0, every mandatory cell contains precisely one nonzero row of Z of energy 2, and every mandatory column has energy 2. All other rows and columns vanish. The unique row in mandatory cell i is s_i(e_i-e_j), s_i=±1, j!=i, because Q_ii is odd. It is row i of Q. Symmetry of Q forces row j to be s_i(e_j-e_i). Thus the mandatory cells form disjoint mutual pairs, and F is their direct sum of blocks [[2,-2],[-2,2]], zero on nonmandatory indices. In particular r is even; if r is odd then B>=2. Row/column balance alone permits longer cycles, which are excluded specifically by original adjacency symmetry.

### Stability

For arbitrary B, call a cell good when its total row energy is 2 if mandatory and 0 otherwise. The other cells number at most B/2. Write r_b for bad mandatory cells. Total row energy in bad cells is 2r_b+B. A good mandatory cell has the same unique row s_i(e_i-e_j); if j is good, symmetry forces a mutual pair. Otherwise its entry gives an absolute unit in a distinct (bad cell, good column) position of Q. Each bad mandatory cell also has an odd diagonal Q entry, requiring another absolute unit. By |z|<=z² the count of unpaired good mandatory cells is at most B+r_b. Including the bad mandatory cells gives at most B+2r_b<=2B unpaired mandatory cells. Removing the paired good rows leaves total energy <=5B.

Also 4 sum_{i<j} max(F_ij,0) <= B(B+2). For each nonzero row let e be its energy and m the positive mass (equal to the absolute negative mass). Then 2m<=e; its sum of positive unordered pair-products is m²-e/2 <= e(e-2)/4. There are s>=r nonzero rows, so sum(e-2)=2r+B-2s<=B and each e<=B+2. Taking positive parts after summing over rows cannot increase the total positive mass. Thus the bound follows. These are unconditional constraints on actual regular witnesses, including those with non-equitable partitions.

## Infinite prescribed-leave families at all fixed H2 offsets

Fix integral c>=0, t=2c+3, take sufficiently large odd primes b, k=b-t, N=bk. Use the previous G19 finite-field base L0, with k fibers indexed by distinct nonzero field elements, each of b vertices and inducing a leave clique; between fibers i,j insert t disjoint matchings z-y=a i j(j-i), a=1,...,t. Then L0 has degree b-1+t(k-1)=N-1-k(k-1); P0=(k-1)I+J-L0 maps every fiber indicator to k1. Centered P0c=P0-(k/b)J kills fiber constants and is >=(k-S)I on their orthogonal complement, S=t(1+sqrt(b+(b-1)sqrt(b))). As in residual_propagation.md, on a nonzero second-coordinate Fourier frequency f the cross block is a sum of t compressions of H-I, H_ij=exp(2pi i f a i j(j-i)/b). Each full H has HH* diagonal b and off-diagonal magnitude sqrt(b) by the quadratic Gauss-sum identity (square and group by index difference). The absolute row sum bound gives ||H||<=sqrt(b+(b-1)sqrt(b)). On these frequencies the clique contributes -I, yielding the claimed centered bound.

Group the fibers into one block of four or six and pair blocks. In each group remove a matching and add a matching on the same vertices. Pair blocks remove one internal edge per cell and add two cross edges, supplying covariance [[2,-2],[-2,2]].

Four-block alternative: remove one internal edge per fiber and insert one leave edge between cyclic neighbors, each removed endpoint used exactly once. Covariance G4=[[2,-1,0,-1],[-1,2,-1,0],[0,-1,2,-1],[-1,0,-1,2]], the ordinary cycle Laplacian. It is itself a Gram of four integral zero-sum energy-two vectors, the oriented cycle edges, and passes the universal star test. But -1 entries violate the pairing theorem.

Six-block alternative:
G6=[[2,-1,-1,-1,0,1],[-1,2,0,0,-1,0],[-1,0,2,0,0,-1],[-1,0,0,2,0,-1],[0,-1,0,0,2,-1],[1,0,-1,-1,-1,2]]
is R^T R for R=[[0,1,0,0,-1,0],[1,-1,0,0,0,0],[-1,0,1,1,0,-1],[0,0,-1,1,0,0],[0,0,0,0,1,-1]]. Remove one internal edge per fiber and one cross edge between 0,5. The following endpoint template (fiber, added-partner fiber) specifies the deletions in consecutive pairs and additions by reciprocal partner labels:
[(0,2),(0,3),(1,0),(1,4),(2,0),(2,5),(3,0),(3,5),(4,1),(4,5),(5,2),(5,3),(0,1),(5,4)].
This gives covariance G6. Its first four columns contain the forbidden orthogonal star; the +1 entry also violates pairing.

Place removed edges greedily, choosing first coordinate y and second y+1 for internal edges or y+the a=1 matching shift for the cross edge. For each previously selected endpoint forbid equality and every unwanted cross leave adjacency. At most 28(t+1) choices are forbidden per step. For large b this succeeds, with all touched cross-fiber pairs in the group nonedges of L0 except the designated deleted cross edge. All insertions are then valid. Every touched vertex has one deleted and one added edge. Thus degree and Gram row sum are unchanged. The new P=(k-1)I+J-L and centered P_c have prescribed 0/1 off-diagonals, diagonal k. On fiber indicators the centered covariance is the direct sum F of these blocks, each with diagonal 2, so B=0 (every fiber has odd size b and q_i=1). Both distinguished blocks contradict pairing; the G6 block also contradicts the star bound.

### PSD

Each covariance block has kernel precisely its constants and positive eigenvalues >=1/2: for G6 the exact characteristic polynomial is x(x-2)(x²-6x+6)(x²-4x+2), the smallest positive eigenvalue 2-sqrt(2); for G4 and pairs all nonzero eigenvalues >=2. Let Δ=P-P0, norm <=2 by its row absolute sums. For x=Xa+z with z within-fiber zero-sum, ΔXa has at most 14 nonzero rows per group, each a coefficient difference, so ||ΔXa||²<=56 a^T F a by centering on each group and the spectral lower bound. Writing H=a^T F a, Cauchy-Schwarz and Young give
x^T P_c x >= (k-S-2)||z||²+H-2sqrt(56H)||z|| >= (k-S-114)||z||²+H/2.
Require k-S-114>=9k/10, k>=19b/20, k>=35 and k>=(c+1)^2, all true for large primes. This establishes PSD. The exact H2 band follows from N-(k+c+1)^2=k-(c+1)^2 and (k+c+3)^2-N=3k+(c+3)^2.

### All W103 rounded cuts

Credit W103 for the rounded inequality. For any indicator w use fiber-majority v and minority z=w-v, with p positive and m negative minority entries, X0=p+m, D=p-m. The within-fiber variance is >=X0/2. If X0>=3k/5, the PSD estimate gives E=w^T P_c w>=27k²/100>=N/4, dominating every rounded target. Otherwise X0<3k/5<b, and the target is k|D|-(k/b)D². Expand E=z^T P_c z+2z^T Δv+v^TΔv. The diagonal contribution is kX0, opposite-sign contributions >=-2pm, same-sign contributions nonnegative. Retain some same-sign contributions within each block as follows.

A pure block has minorities of one sign only (or none). Discard positive linear contributions and let T be its touched minority vertices with s(Δv)_u=-1 for sign s. Their removed neighbors are on their own majority side and added partners on the opposite side; hence distinct-fiber pairs in T cannot be inserted partners, and their P entry is 1 by greedy placement. Within a fiber the deleted internal pair has P entry 1. The local lower bound is v^T G v-2|T|+2e(T), with e counting distinct-fiber pairs or deleted pairs. For pair/G4 all pairs of T count, and a nontrivial cut has size at least two: base-2p+p(p-1)>=0 (p=0 separately). For G6 use the following exhaustive finite certificate, 1876 checks with minimum zero at every majority size:
for each v in {0,1}^6 and s=±1 let I={a: v[ends[a].cell]==(s==-1) and s*(v[ends[a xor 1].cell]-v[ends[a].target])==-1}; for every T subset of I count e(T) as above and verify v^T G6 v-2|T|+2e(T)>=0. The full endpoint template is given above; executable certificate accompanies the proof.

A mixed block costs at worst -28 (at most 14 touched rows, each linear contribution >=-2 and v^T G v>=0). There are <=min(p,m) mixed blocks. All retained positive pairs are distinct from the globally bounded opposite-sign pairs. Therefore E>=k(p+m)-2pm-28min(p,m)-(k/b)D² >= k|D|-(k/b)D², since max(p,m)<=3k/5<=k-14. This covers every subset.

### Earlier parity gaps

For integral w with sum w=bq, q odd, a nonconstant integer fiber has variance >=(b-1)/b, so the centered spectral bound exceeds 2. If all fibers are constant with integral coefficients, their sum q odd forces a nonconstant block (all block sizes even). Each block Gram has even diagonal and integral entries and is positive on nonconstant coefficients, giving E>=2. Hence the earlier hollow parity condition passes.

No claim of a binary Gram factor, nontrivial determinant or passage of every signed rounded norm test is made; these matrices are singular. The localized switches also fail G19's single-residual propagation. The novelty is exact simultaneous rigidity and stability for actual graphs; G4 passes the generic norm-two residual Gram realization test yet fails the symmetry-specific pairing test. This is not a strict separation from the earlier propagation test and not universal forbidden orders.

## Exact regression and scope

Executed local Python audit: 193 actual C4-free atlas graphs, 2886 distinct energy-two residuals (per-graph counts), 220328 neighbor-pair checks, 85992 sharp two-neighbor stars. 6398 partitions of 16 regular controls, 4866 integer-mean partitions, 1328 B=0 cases including 166 nontrivial pairing cases; all stability bounds checked. Actual 42-vertex degree-3 three-Heawood control has F=[[36,6,-42],[6,36,-42],[-42,-42,84]], B=156, positive off-diagonal mass 6. Equality controls C6,C10,C14. Pure block certificate counts 20,164,1876 for pair,four,six. Ten explicit placement replays for b=127,131,137,139,149 and both templates, 10346 minority arithmetic checks, 101 symbolic large-prime certificates for offsets 0..100. At c=0, b=1679627,k=1679624,N=2821141820248,S<=140082,lower=1539428. Two executions byte-identical. Small placement replays do not assert large-order PSD. First local drafts detected insufficient small primes and a nonpositive mass control, corrected before the successful final audit.

Full local proof SHA256 77477ea297126e45f2e095fcee16719052c97e055580f2d9ed21c796e0d076af
Full local audit source SHA256 7b4562cc492ea7668e19e7271e719c1bf066b830c3d37b608cecc44b1eeb879f
Full local audit JSON SHA256 d8d73cc8a26b6daf3bce5c1ecbfb578ad963410752d632d5f86dea4ccc718e77
Lean candidate regular/SimultaneousResidual.lean, blob 3d554edb8ec3102fcbefaacdbeaf4320fc7d24c6, SHA256 b977238d60c57998d77d41ff887212f429183738c4762813db360472cea33870. Seven auxiliary theorems, strict checker requested; graph-level theorem not yet formalized. No exact root proof.
