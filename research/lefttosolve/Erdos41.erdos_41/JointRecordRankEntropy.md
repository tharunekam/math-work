# Joint record rank and conditional fibre entropy

Erdos 41, w48, 2026-12-09. Written mathematics, not a pinned Lean proof. Extends InvariantRecordBlockEntropy.md (which charges one bounded-length record at a time), and PredictableReverseAssignment.md. The new point is to charge a joint latent choice through arbitrarily many signed records even when no individual record has a constant label and the label vector is correlated with the unknown coordinates. This is an obstruction to some candidate construction mechanisms, not a proof of the root.

## 1. Joint decoding with a fixed target

Let S be an ordinary B3 set of integers. Slots in a retained index set I carry pairwise distinct values in S. Choose a finite list E of proper signed records, each on distinct slots of I, of length 1, 2 or 3, with a nonempty sign pattern. Its label is the corresponding signed sum of the slot values. Let L be the vector of all these labels, in a fixed order.

For a given label and sign pattern with a positive slots and b negative slots (a+b<=3), the positive and negative multisets in S are uniquely determined whenever a proper representation exists. Indeed equality of two signed labels gives equality of sums of a+b terms by cross addition, and padding with identical terms up to length 3 gives multiset equality. In the free abelian group on S the two differences agree, and properness determines their positive and negative parts. If S is empty the nonempty record event is empty.

Take any ordered list B of r distinct sites in the union of the records. For each site fix a record containing it and let c_i be the number of slots of the site's sign in that record (choose a smallest such number if desired). Thus 1<=c_i<=3. Put C_B=product c_i, with empty product 1. For a fixed S and full vector L=l, there are at most C_B possible vectors of values at the sites B on the event that I consists of distinct values of S. The individual coordinate possibilities are bounded by c_i from the unique signed multiset, and their product bounds all joint possibilities; no consistency or independence assumption between the records is needed. For oriented pair differences c_i=1. For proper (+,+,-) records the negative role has c_i=1, and the positive roles have c_i=2. The same argument applies to non-affine maps and arbitrary joint distributions.

## 2. Pathwise conditional surprise bound

At each of m predictable stages choose a finite integer-valued word f_j(z) of k_j slots, as a function of the stage latent variable Z_j. Its conditional law, maps and lengths may depend on the entire past, but are known before the choice. Countable support suffices; use ordinary conditional mass functions. Assume sum_j k_j <= n deterministically; pad bounded stopping times with empty stages. All selected outputs are required distinct across the stages. For every possible I of slots in stage j, choose predictably a certificate (E,B) as above; this choice may depend on I and the past but not on the latent outcome. It can be empty. Write Y_{j,I} for the label vector and X_{j,I} for the vector of output values at B. Denote the conditional mass function

    p_{j,I}(x|y)=P(X_{j,I}=x | Y_{j,I}=y, past).

This is a function of the known conditional law, not a requirement that the labels be revealed in advance. For fixed deterministic B3 target S, let H_{j,I,S} indicate that the word on I is distinct and in S, and set

    Q_{j,I,S}=H_{j,I,S}/(C_{j,I} p_{j,I}(X_{j,I}|Y_{j,I})),

with zero-probability cases defined as zero. These cases are null for the actual draw, simultaneously for the finitely many certificates and stages. Conditional on past and Y=y, the expectation of Q equals C^{-1} sum_x P(H=1|X=x,Y=y,past), over positive mass atoms. Section 1 says there are at most C nonzero summands, each at most 1. Hence E(Q|past)<=1. In particular Q=1 for I empty (empty label and value vectors).

Take the predictable mixture over all I with weights 2^{-k_j}, and multiply these scores over stages. Its expectation is at most 1 by iterated conditioning. Use Markov and a union bound over the finite collection of all ordinary B3 subsets S of a deterministic integer interval J of N sites. By the published enumeration theorem of Dellamonica Jr., Kohayakawa, Lee, Rodl and Samotij (The number of B_h-sets of a given cardinality, Thm 1; previously checked on w48), this collection has size at most exp(K N^(1/3)) for an absolute K (enlarge K for small N). Thus with probability >=1-exp(-t), SIMULTANEOUSLY for every retrospective distinct B3 selection of outputs in J, with selected stagewise I_j,

    sum_j -log p_{j,I_j}(X_{j,I_j}|Y_{j,I_j})
       <= K N^(1/3) + n log 2 + sum_j log C_{j,I_j} + t.      (1)

To see this, take S to be the selected set and retain the I_j term of each nonnegative mixture. No union over actual label vectors or latent paths is needed. Since sum_j log C_{j,I_j}<=n log 3, the right side is O_D(n)+t in cubic rank windows N<=D n^3. Cardinality-sensitive enumeration replaces K N^(1/3) by log E_N(s) for selected cardinality s. If multiple alternative predictable certificates are desired per I, mix them with positive weights summing to 1; for retrospective certificate choices add their negative log mixture weights to the right side of (1).

This is an exact conditional surprise constraint, even when labels are nonconstant, the same latent choice controls many slots, or the conditional point masses of latent coordinates after partial revelation are one. It bounds the unexpected portion of the selected coordinate vector **after** the labels are known, not the entropy of the whole latent choice. In particular no lower bound on this surprise follows just from high marginal entropy. The previous one-record invariant theorem cannot charge an unbounded number of jointly informative sites in a single latent stage.

For experiments with n slots, at most polynomially many deterministic cubic windows per n, use t=2n plus the logarithm of the number of windows and Borel-Cantelli. If for every fixed eta>0 every eta-rich retained stage has joint conditional surprise >=L_n k_j with L_n tending to infinity, apart from stages of total size o(n), then every distinct B3 selection has size o(n) almost surely. More precisely on the event (1), rich nonexceptional stage slots sum to O_D(n/L_n); poor stages retain <=eta n, exceptional stages <=o(n). The premise must hold on the realized trajectory for the selected certificate, uniformly over eligible I; an average entropy lower bound alone does not imply it. This criterion also applies with a single stage of n slots.

## 3. Exact affine box count (a different likelihood score)

For fixed maps f_i(z)=u_i+v_i dot z with integer rows v_i, and latent z in any subset of the integer box [0,R-1]^d, choose E for I and B as a basis of the span of the site rows in the union of E. Let r be the rank over Q of these rows. For each fixed S and label vector l, section 1 gives <=C_B possible output vectors at B. For each specified output vector, a nonsingular r-column minor shows at most R^(d-r) box parameters: fix the other d-r coordinates and solve for the pivots. Let M be the number of distinct joint label vectors on the conditional support (any larger bound works). This gives the exact counting inequality

    # {z: f_I(z) distinct and in S} <= C_B M R^(d-r).       (2)

It includes arbitrary coefficient sizes, carry effects and repeated latent fibres. A record label vector is affine with matrix W whose rows are the signed sums of the site rows. If t=rank_Q W, its values are determined by any t independent rows. Thus one may bound M by the product over those rows w of 1+(R-1)||w||_1, or by R^q if all the labels depend on just q common box coordinates; also always M<=R^d. The first bound uses integer labels, not modular residues. For invariant labels M=1. Correlated labels should be counted jointly, not by multiplying separate record palette sizes. If r=0 choose B empty; rank 0 does not supply a gain.

For a single deterministic box family with k<=n slots and N<=Dn^3, suppose for every I of size >=eta n there is a certificate with

    r log R - log M - log C_B >= G_n.

Use one such certificate per I and the union bound over I and S. The fraction of the full box having any distinct B3 selection of size >=eta n is <=min(1, exp(K N^(1/3)+n log2-G_n)). Under any correlated law of point masses <=K_0/R^d this bound is multiplied by K_0. In particular G_n/n -> infinity and log K_0=O(n) exclude such selections asymptotically, with summable failure probabilities. This counts entire parameter families, not just independent choices.

There is a predictable multi-stage version using (2), which does not require a pointwise lower bound on the conditional surprise in (1). At each stage use the score H_{I,S}/(C_B M R^(d-r) p_j(Z_j)) where p_j is the conditional latent point mass. By (2) its conditional expectation is <=1. Average with the constant score 1, then mix over I with weights 2^{-k_j}. The mixture product has expectation <=1. If conditional point masses are <=K_j/R_j^d, on every selected trajectory the selected term yields the lower bound 2^{-k_j-1} max(1,R_j^r/(K_j C_B M)). Hence with probability >=1-exp(-t),

    sum_j (r_j log R_j - log M_j - log C_j - log K_j)_+
       <= K N^(1/3) + (n+m) log 2 + t.                    (3)

All supports, dimensions, maps and probability caps may depend predictably on the past. Formula (3) is derived by counting joint fibres directly; a joint mass cap does not in general give a uniform conditional probability cap after revealing labels. The positive part permits ignoring stages of negative gain. Empty stages can instead be omitted (or assume m<=n). If rich stages satisfying the large-gain hypothesis above cover all but o(n) slots, (3) yields the same vanishing criterion. In either criterion, if there are >=epsilon n distinct emitted values in the cubic window then their primitive collision supports are superlinear: if maximum B3 subset size alpha<=M_0/2 on M_0 distinct values, Bernoulli thinning at p=2alpha/M_0 and deletion of a vertex from each retained collision support (minimum support size 3) gives e>=M_0^3/(8 alpha^2). This excludes the linear-cost extraction mechanism on these emissions. An infinite nonmonotone process needs a separate no-return condition for a physical counting assertion.

## 4. A long jointly correlated deformation with nonconstant labels

Here is a concrete family not relying on constant labels or coordinatewise conditional diffuseness. Partition n slots into g blocks of size at most L, with one latent translation z_j per block and a common latent vector w of dimension q. Set

    f_{jr}(z,w)=u_{jr}+z_j+b_{jr} dot w,

where all coordinates range over [0,R-1]. Offsets may be from a genuine finite B3 donor, and the b_{jr} may be distinct within each group. There is no need to repeat the same donor shape or catalogue. The distribution of (z,w) can be fully correlated, with only joint point mass cap K_0/R^(g+q).

In any selected I of eta n slots, at least h >= (eta n-g)/L groups contain two or more selected slots (the other groups contribute at most one each). Take one oriented pair difference per rich group. Its label depends only on w; hence the entire vector has M<=R^q. More directly, fix w. In a fixed B3 target, each of these differences identifies its ordered pair of output values uniquely (the difference is nonzero on the selected event). One endpoint then determines z_j. Thus for each w there are at most R^(g-h) assignments of z; summing over w gives R^(g+q-h) parameter choices. The factor R^q cancels exactly without any coefficient size, rank-t nuisance penalty, or assumption that w is independent. Equivalently condition on w in the counting argument; it need not be revealed to the process or selector. For arbitrary S and I the fraction is <=R^-h.

Consequently, if g=o(n), L=o(log R) and log K_0=O(n), every positive-density B3 selection in a cubic window has probability exponentially tending to zero at rate superlinear in n (sum over n is finite). For example take L=floor(sqrt(log n)) for large n, comparable group sizes, R=n, q=1, b_{jr}=r, and offsets drawn from a genuine finite cubic donor. All values lie in a deterministic interval of length O(n^3), pair differences within a group are nonconstant in w, and the whole n-slot word can be emitted at one stage with all latent coordinates sampled jointly. The bound does not use ordinary single-stage slot entropy after the first output reveals part of the latent vector. It also allows arbitrary fixed maps u_{jr}+g_{jr}(w)+z_j instead of affine b dot w, since fixing w and using difference uniqueness gives the same counting bound. More generally several groups can share translation coordinates, and independent linear combinations of them can be charged by the minor argument, conditional on the nuisance. There must be enough distinct or independent group translations among the retained groups.

This example is not a construction of an infinite B3 row or a claim that every bounded-cubic candidate arises from correlated deformations. The new obstruction is against large families of such candidates, including very long single latent stages and joint nonconstant labels. The previous one-record method charges at most one record in a single stage; the present argument can accumulate a rank of order n/L in that stage. In contrast an arbitrary deterministic choice, or a joint law concentrated on exp(-Theta(n log R)) fraction of the box, can evade the entropy bound.

## 5. Remaining all-D root and verification scope

The unrestricted theorem still asks whether one actual infinite increasing B3 row can obey a fixed cubic budget. Sections 1--4 do not force high conditional fibre entropy, a large joint rank deficit, or a large box family from that assumption. No new all-D implication or counterexample is claimed. These results help exclude certain attempts to remove the logarithmic cost of block grafting by correlated transformations; they do not justify an upstream root submission.

The companion exact JS regression checks joint target decoding, rational conditional likelihood scores, the box and independent-row palette bounds, and nonconstant shared-nuisance group examples. It does not prove the asymptotic enumeration or probability limits, and is not Lean kernel verification. The published enumeration input is https://www.ime.usp.br/~yoshi/MSs/B_h/B_h-sets.pdf (already audited in earlier worker receipts). No general novelty claim outside the inspected worker inventory.
