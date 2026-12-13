# Actual quotient-tree growth with noninjective digit alphabets

Research only: Erdos661.erdos_661. This is a different scope from the live generation 162 rectangular-residue fiber-energy/checker work. It extends the generation 160 max-convolution lemma to actual quotient trees, including arbitrary carry ambiguity, variable split-prime radices and different color masks. It is not a root proof.

## Local inequality (one proper support suffices)

Let p be prime, q>=2 an integer, beta=1/2+1/(64 q^5), and x,y nonnegative weights on F_p, each supported on at most q elements. If at least one support is proper in F_p, then

    sum_r max_(a-b=r) (x_a y_b)^beta >= (sum x sum y)^beta.    (1)

No requirement that q<p. The two supports can be different and need not be translates of any common alphabet. Empty maxima are zero.

Proof. Normalize both totals to 1 (the zero-total case is trivial). Put u=sqrt(x), v=sqrt(y), swapping colors and negating r if needed so v has proper support. Write m_r=max_(a-b=r) u_a v_b and S_r=sum_(a-b=r) u_a v_b. Cauchy-Schwarz gives S_r<=1. Since sum_(a-b=r) x_a y_b <=m_r S_r, F(1/2)=sum m_r >=1+sum m_r(1-S_r), where F(t)=sum max_(a-b=r)(x_a y_b)^t.

If s=1-max x and t=1-max y are both <=1/16, choose maxima a0,b0. At r0=a0-b0 the contribution at exponent beta is at least (1-s)(1-t)>=1-s-t. The off-r0 pairs (a,b0), a!=a0, have distinct r and total at least (1-t)^beta s^beta; likewise (a0,b), b!=b0, give (1-s)^beta t^beta. Use half the sum, not the sum, if these two residue families overlap. Since 1/2<=beta<=5/8 and s,t<=1/16, s^beta>=2sqrt(2)s and t^beta>=2sqrt(2)t (also at zero). Thus the off-r0 contribution is >=(15sqrt(2)/16)(s+t)>=s+t.

Otherwise one distribution has two entries >=1/q and >=1/(16q), respectively, by the off-maximum mass bound. Pair them with a maximum of the other distribution, giving distinct shifts r1,r2 with m_ri>=1/(4q). For any nonzero d, start at a maximum of v, of size >=1/sqrt(q). Because v has proper support and d generates F_p, a zero is encountered within at most q steps. Telescoping and Cauchy-Schwarz along distinct successive edges give ||v-T_d v||_2>=1/q. Hence at least one S_ri<=1-1/(8q^2), by the triangle inequality for the two shifted copies of v. It follows F(1/2)>=1+1/(32q^3). Each maximum of powers of numbers in [0,1] is 1-Lipschitz in the exponent for exponent>=1/2 (derivative bounded by 2/e); at most q^2 nonempty residues. Thus F(beta)>=1+1/(64q^3). This proves (1).

For arbitrary supports, even both full or very large, always

    F(beta) >= p^(1-2beta) (sum x sum y)^beta.              (2)

Indeed F(1/2)>=1 after normalization by the argument above, which did not use properness. Convexity applied to the p numbers m_r gives sum m_r^(2beta)>=p^(1-2beta)(sum m_r)^(2beta). This includes singleton supports and all primes.

## Actual quotient-tree theorem

Let A,B be nonempty finite subsets of Z[i], disjoint for the eventual distance application. Choose a finite sequence of Gaussian primes h_1,...,h_k of rational prime norm p_j (repetitions allowed), and let beta be as above. At depth j, split each nonempty current set S into its actual residue classes modulo h_j, choose a fixed Gaussian representative c_r for each residue, and pass to the child (S_r-c_r)/h_j. The map to the child is injective. Use the same prime sequence on both colors. A pair of nodes is bad at depth j if either support has >q children or both supports are full (p_j children). Let B_* be the maximum of the product of p_j over bad depths along any pair of simultaneous root-to-leaf paths (the paths need not attain a common label). An empty product is 1. Let M>=1 bound the sizes of every leaf in both trees.

Then the actual number V=|A-B| of distinct Gaussian difference vectors satisfies

    V >= (|A||B|)^beta / (M B_*)^(2beta-1).               (3)

In particular, in the balanced case |A|=|B|=n, with X an upper bound on every positive squared mixed distance, the complete attained palette K satisfies

    K >= n * (n/(M B_*))^(2beta-1) / (4 max_(1<=L<=X) tau(L)).   (4)

Proof. At a terminal pair of nodes X0,Y0, a fixed opposite pin gives |X0-Y0|>=max(|X0|,|Y0|)>0. Since |X0||Y0|<=M^2, this is at least (|X0||Y0|)^beta/M^(2beta-1). At a nonterminal pair with children X_a,Y_b, actual vectors for that pair are c_a-c_b+h_j(X_a-Y_b). They have cardinality |X_a-Y_b| and are separated across distinct residue differences a-b. For equal residues, retain only the largest set; no assumption about carries or overlap. At each child pair use induction with its own maximum remaining path product. Bound all child penalties by their maximum. Apply (1) at a good pair and (2) at a bad pair. The latter multiplies the denominator by p_j^(2beta-1), exactly the recursive definition of the maximal bad-path product. This proves (3). For (4), each positive L has at most 4 tau(L) Gaussian representations. This is an actual complete-palette lower bound, not an admissible-residue or vector-envelope count.

A sufficient asymptotic obstruction is log(n/(M B_*))>=delta log n for fixed delta>0 and log X=o(log n log log n): the classical divisor bound gives max tau(L)=n^o(1), so K/n grows by a positive power of n up to n^o(1). In particular all masks with both supports <=q, no simultaneous full supports, and terminal occupancy M<=n^(1-delta) are excluded in this height range. The theorem permits either color to have full branching at some nodes; only simultaneous fullness costs the factor (when both sizes<=q). It does not require word representations to be injective. A finite observed tree does not establish the asymptotic hypothesis.

## Explicit variable-radix delayed alphabet family

Choose gamma_j Gaussian primes of odd split rational norms p_j>=5, h_j=conj(gamma_j), with a consistent orientation for every repeated rational prime. Thus every gamma_i is coprime to every h_j. Put P=product p_j and W_j=(product_(t<=j) gamma_t)(product_(t>j) h_t), for j=0,...,k. All W_j have norm P and h_j W_j=gamma_j W_(j-1). Let k>=2. The bottom digit alphabet C0={0,1,i,1+i}; for 1<=j<=k-1 use the genuinely noninjective quotient alphabet

    C_j={0,1,h_j v_j,1+h_j v_j}.

Use v1=1 and for j>=2 choose the centered rational integer v_j satisfying gamma_j v_j=2 mod h_(j-1). This is possible in the prime field, and v_j is nonzero. Define A as the set of actual sums of c_j W_j for 0<=j<k and B=A+W_k. Modulo h_k these are disjoint because all free weights contain h_k and W_k is a unit.

Writing c_j=u_j+h_j v_j t_j, u_j,t_j in {0,1}, transport the delayed term to the preceding digit: h_j v_j t_j W_j=gamma_j v_j t_j W_(j-1). The effective digits are D0=C0+gamma1{0,1} (eight distinct values since |gamma1|>sqrt(2)), D_j={0,1,gamma_(j+1)v_(j+1),1+gamma_(j+1)v_(j+1)} for 1<=j<=k-2 (injective residues 0,1,2,3 mod h_j), and D_(k-1)={0,1}. The independent original variables are used exactly once in this rewriting. Peeling in descending prime order h_k,...,h_1 shows that every original word has a distinct actual value: at every internal step the effective leading digit is uniquely determined (leading weight a unit times it); the remaining values undergo only a common translation and division. The final D0 is injective as actual Gaussian points. Thus |A|=|B|=8*4^(k-2)*2=4^k. All quotient tree nodes have at most four children and terminal occupancies at most eight. This holds for arbitrary actual submasks, by restriction. In particular for every balanced submask of size n, (4) holds with q=4, M=8, B_*=1, without any original-alphabet injectivity assumption.

This is a balanced coordinate construction in variable prime radices with actual collisions in the original quotient digits, not merely a modular envelope. In the buffered case the delays are exactly undone by reparameterization, so it cannot produce a root-scale gain when the height criterion holds. Other choices of v need not have injective effective digits; (3) still applies using their actual trees.

For an infinite subperiod example with unbounded selected distinct-prime weighted mass, choose finite split-prime blocks with sum(log(p)/p)>=1 each and arbitrary separation from earlier blocks. Such blocks exist from the divergence of the prime reciprocal sum in the progression 1 mod 4: log zeta(s)+log L(s,chi_4)=2 sum_(p=1 mod4) p^(-s)+O(1), and L(s,chi_4) tends to pi/4 as s decreases to 1. Between blocks append enough repetitions of an earlier fixed prime of norm 5, consistently oriented, that at block checkpoints log P=O(k), log p_max=o(k). The padding can be chosen after each finite block. Since |v_j|<=p_max/2 and |W_j|=sqrt(P), all physical coordinates have magnitude R<=sqrt(P)(1+k(2+p_max^(3/2))). By padding further if necessary R/P tends to zero and log(4R^2)=O(k). For every sequence of exponentially sized balanced submasks (log n>=delta*k), formula (4) excludes the desired little-o at these checkpoints. This is not an obstruction for arbitrary unpadded growing denominators; if log X is too large, the divisor factor can overwhelm the gain.

## Exact finite evidence

See experiment.js, replay.py, results.json and python-results.json. Seven radix lists, four digit choices (square control, v=1, v=i, buffered), 28 disjoint balanced configurations; each has n=4^k, primitive attained squared-distance spectrum and R^2<P^2. Exactly 13,385,728 mixed edges per implementation. Separate BigInt JS direct edge enumeration and Python direct weight-product construction/vector histogram with independent two-direction pinned census produce identical complete canonical output, confirmed by Git blob SHA. The polynomial rolling digest is a diagnostic; the complete JSON equality also checks K,V,pinned summaries, radius, gcd, tree counts and control palette. For v=1 at p=5 the actual tree has up to two full levels along a path and leaf size 24 at k=5, demonstrating the relevance of (2). All buffered cases have max four children and max leaf eight. The best relative improvement here is v=i at p=17,k=5 (34101 actual labels vs 43848 square control); every case is far worse than the compact checkerboard control (398 labels at n=1024). The two separated-block lists have injective pins in all eight cases.

## Review and boundaries

The prior max-convolution proof is reused only for its actual weighted estimate; the novelty here is the one-proper-side relaxation, unrestricted penalty, and recursion on actual point fibers with terminal occupancy and path-dependent simultaneous fullness. Checked that the translation in a child need not be zero, that differences with congruent residues may overlap, and that leaf occupancy does not assume injective word representation. In the explicit buffered family the initial bottom alphabet has eight effective values because two translates of a unit square are disjoint. The norm bound is about the actual coordinates, not a CRT representative search. The comparison controls have equal n and same radices but not equal physical radii; compact checkerboard is included to prevent interpreting a relative saving as root progress. Finite weighted mass is small; the padded infinite extension is a proof, not an experiment. Same-worker separate implementation and ordinary review, no external independent reviewer. No complete root, no official checker acceptance, and no publication eligibility.
