# Adaptive scattered-digit / physical-bin energy at nearly two-thirds modulus scale

Written partial theorem; not a Lean kernel certificate. This recovers the uncommitted JointArithmeticBinEnergy checkpoint and strengthens it: common arithmetic moduli need not be limited to H^(1/6); the alphabet can approach H^(2/3) on narrower logarithmic grids. The estimate extends to genuinely scattered digit blocks with explicit carry cost, unlike the earlier single projection in ScatteredDigitInformation.md or untagged DoubleScaleRankGaps.md.

## Exact packing

Let P be a nonempty subset of an ordinary integer B3 set in [0,H), H an integer >=1, and let B_i be mutually disjoint subsets of the same set, disjoint from P, each of diameter <H. Put p=|P| and M=sum |B_i|. Use either of these projection maps pi into a finite additive group G of size R:
* pi(x)=x mod R, where 1<=R<=H; set d=1.
* H=2^h, choose s disjoint maximal runs of digit positions [l,l+k) among positions 0,...,h-1, and let pi(x) be the corresponding tuple floor(x/2^l) mod 2^k, with coordinatewise addition. R is the product of the 2^k; set d=3^s. Use Euclidean quotients also for negative integers.

Let u and v_i count projections of P and B_i respectively. Convolution and the squared l2 norm are unnormalized. Set C=d(floor(3H/R)+1). Then

    sum_i ||u*v_i||_2^2 <= p C + M ||u||_2^2.                  (1)

Indeed, expand the energy as a count of x,y,x',z with pi(x)+pi(y)=pi(x')+pi(z). When y=z the exact count is M||u||_2^2. Otherwise the signed integer w=x+y-z belongs to [-H,2H) and is distinct for every (x,y,z), over all i: equality gives x+y+z'=x'+y'+z; B3 first identifies the sole anchor x=x', then cancellation and y!=z identify y=y',z=z'. The projection of w differs from pi(x') by one of at most d carry vectors, each coordinate in {-1,0,1} (or no error in the residue case). This follows by taking the Euclidean quotient of the sum of two low remainders minus the third low remainder. For each x' there are at most C such signed labels, since a given projection fiber in [-H,2H) has at most floor(3H/R)+1 integers (exactly 3H/R for the digit case by periodicity of period H). This proves (1). In the residue case the off-diagonal term is exactly sum_r u(r)n(r), where n counts the distinct signed labels in residue r. Fourier orthogonality then gives sum_xi |u_hat(xi)|^2 sum_i|v_i_hat(xi)|^2 <= p(3H+R)+RM||u||^2. For arbitrary digit selections the carry inclusion suffices, no independence of carries is assumed.

For alpha=u/p, beta_i=v_i/n where n is the size of a shell partitioned into the B_i, the joint law of the physical bin and the sum of the two projected inputs has entries (alpha*beta_i)(r). For each bin where alpha and v_i/|B_i| put masses >=delta and >=eta on sets S,T_i, Cauchy-Schwarz gives ||alpha*beta_i||^2 >= delta^2 eta^2 (|B_i|/n)^2/|S+T_i|. This needs no independence between physical bins and projected digits.

## Anchor collision bound, including the diagonal

Write U=max u and T=sum_r u(r)(u(r)-1). Fix a projection with count U. Use reduced signed triples a+x-y of P with pi(a) fixed, pi(x)=pi(y), and y different from both positives; order the two positives only when their projections agree. The signed labels are distinct by B3, and pi(a+x-y) lies in the carry neighborhood of pi(a). Their exact count is U[T-U(U-1)/2], hence UT<=2C. Since T<=pU we have T^2<=2Cp. (This is the argument of ScatteredDigitInformation.md, also valid for non-power-of-two residue moduli.) In particular

    ||u||^2/p^2 <= 1/p + sqrt(2C/p^3).                       (2)

Since R<=H, C<=4dH/R. If p>=c H^(1/3), then

    (R/d)||u||^2/p^2 <= O_c(R/H^(1/3)+sqrt(R)).               (3)

The improvement over a trivial diagonal bound is essential when the modulus is large.

## Grid theorem with variable width

Assume a hypothetical increasing infinite B3 row f has a n^3<=f(n)<=D n^3 eventually for fixed a,D>0 (the lower bound follows also from triple packing). Let K go to infinity, and choose an integer L=L(K) going to infinity with L<=K/4. Choose k uniformly in [K,2K) and t uniformly in [L,2L] as integers. Set N=2^k, n=N/2, h=8^(-t), H=h N^3=2^(3 ell), ell=k-t. Use all ranks N/2<=i<N, grouped into bins [bH,(b+1)H). For each distinct H choose *any* one of the projection maps above, possibly depending on the complete row and K, subject to

    R <= 2^(2 ell-4L) = H^(2/3) 2^(-4L).                    (4)

Its choice must be common to all shells at that H. For large K the old anchors P=A intersect [0,H) lie strictly below all participating shells, and p>=c_D H^(1/3). For that H let alpha=u/p, w_b=v_b/n in a given shell. Define the normalized projected energy E=(R/d) sum_b ||alpha*w_b||^2.

For fixed H, the shell bins are disjoint across all corresponding k,t, and h^(-2/3)/n^2=4/H^(2/3). Applying (1) to the entire family gives

    sum_(k,t): fixed H h^(-2/3) E
     <= 4 R C/(d H^(2/3) p)
        + 4 M (R/d)||u||^2/(H^(2/3)p^2).

The first term is O_D(1). The total late count M<=2^(ell+2L+1) by geometric summation. By (3) the second is bounded by O_D(2^(2L-ell)(R/2^ell+sqrt R)), which by (4) is O_D(1+2^(-2L)). There are O(K) distinct H and K(L+1) grid pairs. Therefore, uniformly over these adaptive common projection choices,

    E_(k,t)[ h^(-2/3) (R/d) sum_b ||alpha*w_b||^2 ] <= C_D/L. (5)

The same proof applies to finite prefixes containing all indicated ranks and anchors and satisfying the specified bounds. For every fixed epsilon>0, Markov gives outside at most epsilon of grid pairs a lower bound on joint collision entropy of the physical bin B and projected sum Z:

    H2(B,Z) >= log R + (2/3)log(1/h)+log L-log d-O_(D,epsilon)(1).

Every quotient homomorphism of the selected group of size R' also has the bound with log R' in place of log R and the same carry cost d: projected l2 energy increases by at most R/R' by Cauchy-Schwarz in fibers. In particular one gets all divisors of a selected common residue modulus simultaneously, or all subcollections of the selected digit blocks. By Shannon entropy >= collision entropy, H(Z|B) reaches log R up to the carry cost and constants whenever H(B)<=(2/3)log(1/h)+log L+O(1); also H(Z|B)<=H(pi(old anchor))+H(pi(late value)|B) by independent sampling of the anchor. Alternatively the earlier support lower bound and (5) exclude simultaneous low sumset support in a positive proportion of bins whenever the resulting normalized gain diverges faster than d/L.

For the original band t in [ceil(K/8),floor(K/4)] the same proof permits R<=H^(4/9) (since ell>=3K/4 and 2ell-4(K/8)>=(4/3)ell), with average O(1/K), improving the former H^(1/6) range. For L=o(K) one may reach R=H^(2/3-o(1)); for example L=ceil(log2 K) loses only a polynomial factor. For scattered digits the entropy penalty is s log 3. The theorem does not require the selected positions to be consecutive or the projected residues independent of the physical bins.

## Verification and scope

Deterministic exact finite regression: {"rows":36,"configs":4641,"labels":19674,"carryChecks":30572,"anchorChecks":9282,"energyChecks":13923}. The script checks B3 directly, signed-label uniqueness, all carry inclusions, anchor collision inequalities, the exact energy expansion and the resulting capacities. These are finite tests, not kernel validation of the asymptotic theorem.

Re-read current STATE and 29 intervening commits since 1f9caca157fd3702e678a6ebf2b6db4d4faf0ffd; existing DoubleScaleRankGaps, ScatteredDigitInformation, MiddleDigitProjection, MarkedShellRecurrence and latest MinimalBatchObstructions, AllOrderProjectiveRadixExtension reviewed. Official desk lists exact root open and zero active agents in the retrieved brief. All four depth15 range receipts (1420726015,1520066998,952479364,1508493540 visits) plus opening 33608892 reconcile to 5435374809 visits, contiguous 38690 seeds and consistent source/binary pins. All five jobs 47496292885 passed. The primitive-quartic receipt for source 830d1edc5b3a still has a genuine orientation error; later repair workflow 47638255910 was queued. No numerical global lower bound promoted to kernel status. Historical comparison inventory limited; novelty is relative to inspected notes.

There is no general forced concentration of these joint projected sums under an unrestricted cubic budget. Thus the root remains open. This theorem does not supply a root proof, official checker verdict, or upstream filing, and no enumeration was repeated.
