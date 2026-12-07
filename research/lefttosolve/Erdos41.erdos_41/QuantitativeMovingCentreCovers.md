# Cubic price as a function of the number of centres covering the scales

Fix c>0, an initial index j₀, and an integer R sufficiently large in terms of c. Write H_j=R^j. A centre y serves scale j in a finite ordinary B₃ parent A if its radius-H_j interval contains at least c H_j^(1/3) members of A. Let p_A(j) be the smallest number of centres that, together, serve every scale j₀,…,j, counting a scale as served when one of the centres serves it. These optimal covers need not be nested. Suppose common parents for arbitrarily large final scales J satisfy p_A(j)≤K(j) on each prefix up to J, for a nondecreasing envelope K. The parents and all centres may change with J.

There exists a single ordinary infinite B₃ sequence satisfying

    b_n ≤ C n³ (2+K(j(n)))^(1+√2+o(1)),
    j(n) = max(j₀,ceil(3 log_R(n/a))).

Here c,R,j₀ determine a>0 and C, and the exponent error tends to zero as K grows. For a bounded K the estimate means bounded cubic price. More quantitatively, for any fixed horizon J, a single cover by p centres already gives a true B₃ prefix of length at least floor(a H_J^(1/3)), with b_n≤C(1+p)² n³ throughout that prefix. This finite conclusion requires only a cover at the final horizon. If D_N is the least possible maximum b_i/i³ up to length N among true integer B₃ rows (indices start at 1), then

    D_floor(aH_J^(1/3)) ≤ C(1+p_A(J))².

The constants in the finite implication are independent of p. The definition requires the full local count c H_j^(1/3) near one serving centre at each scale. A lower bound on the count only in a union of p intervals gives a bound with c/p in place of c. The assertion for infinitely growing K requires prefix control in each common parent. Optimizing separate finite parents at separate scales is insufficient.

## Coherent labels from changing covers

Within one finite parent group the indices j into consecutive bands according to the least r≥0 with p_A(j)≤2^r. Use an optimal cover for the last index of each nonempty band throughout that band. The union of the centres introduced by the end of band r has size at most 1+2+…+2^r<2^(r+1)≤4p_A(j) for j in that band (the p=1 case is immediate). Give the centres consecutive labels as they first enter and use a separate signed label for each orientation. Every label used by time j is at most 8K(j), regardless of where the centres lie or which optimal covers occur. Repeated centres in different bands can share a label, though this is unnecessary.

## Radial thinning and cancellation

In an integer interval of diameter L the number m of sites from a B₃ parent satisfies binom(m+2,3)≤3L+1. Choose a small fixed δ>0 depending on c. At any served scale near its selected centre y, the sites with |a−y|<δH_j are therefore fewer than cH_j^(1/3)/4 for sufficiently large j; a fixed initial segment can be absorbed into the constants. We may take integer centres, or round to one and enlarge the radius by one, uniformly adjusting constants. Split the remaining sites by sign and into a bounded number of radial intervals [uH_j,(1+ε)uH_j], where δ≤u≤1 and ε=1/10. One signed interval retains a fixed positive multiple of H_j^(1/3). Retain exactly ceil(aH_j^(1/3)) previously unused sites from such a bin, taking a small enough and R large enough. Indeed the sum of all earlier quotas is bounded by a geometric series and is smaller than half the available bin size for all large j. Shifting j₀ upward by a fixed amount in this construction merely changes C (and potentially a) in the displayed bounds.

Represent the retained sites by their unsigned radial distances x=|a−y|. Every selected block has one signed-centre label. If two sums of three raw distances are equal, the largest scale j occurs with the same multiplicity on both sides. An unequal multiplicity leaves at least uH_j from the leading endpoints, while the contributions from the widths of the top bins and the lower scales together are bounded by 3εuH_j+3H_j/R<uH_j. Thus at least one common top label cancels in a simultaneous equality of the raw sums and label-tag sums. Distinct Sidon tags for the signed labels recover the colours still present, since at most two terms on each side remain. Padding proves the required uniqueness also for one or zero terms. The full label multisets agree.

Now x=σ(a−y), σ∈{−1,1}. Equal multiplicities of each signed centre cancel its centre terms. Moving the negatively signed sites to the opposite sides leaves three original parent sites on each side, because the total negative counts agree. The parent's B₃ property gives equality of the new multisets. Each selected parent site is used only once and has a fixed sign; separating sites of each sign recovers the original triple. Thus equality of the two scalar sums determines the multiset of labelled raw sites, including repeated terms.

## Quadratic finite cost, with explicit elementary tags

For m signed labels choose an odd prime p≥m of size O(m) (Bertrand's postulate). For 0≤r<m take t_r=2pr+(r² mod p). Equal two-sums recover the ordinary r+s by division by 2p, and then recover r²+s² modulo p from the remainder. Their sum and product modulo p recover the two residues as the roots of one quadratic, hence recover the unordered index pair. The largest tag is O(m²). With M=3 max(t_r)+1 (or M=1 for just one zero tag), the encoding x↦Mx+t_r decodes both scalar sums via division and remainder. Each encoded member of block j is at most C(1+p_A(J))²H_j. Taking the first block whose quota reaches n gives the finite bound. This saves one factor of the number of centres relative to translating and encoding arbitrary signed B₃ tags without using the radial top block.

## Interleaving an arbitrary slowly growing tag envelope

For varying K use a single increasing Sidon sequence t_r=r^(1+√2+o(1)) from Cilleruelo, *Infinite Sidon sequences*, https://arxiv.org/abs/1209.0326 . The diagonal finite-block compactness argument applies to the pairs (value, signed label), finite in number at each fixed scale. Any bad equality with matching label multisets would already occur in a common finite parent. It remains to combine the tag and raw sums with overhead depending on the tag envelope, even if K grows extremely slowly.

Let ℓ_j=ceil(log₂(1+H_j)), let T_j be a nondecreasing integer bound for all tags to date (e.g. t_ceil(8K(j))), and let s_j be the number of binary digits needed for T_j, taking zero digits for zero. Partition tag bit positions into [h²,(h+1)²) for h=0,1,… . Insert this field at the raw bit boundary ℓ_m where m is the FIRST scale with s_m>h². A field whose threshold is never reached is omitted. At each such boundary write the raw data since the previous boundary, its two zero guard bits, the scheduled tag field, and two more zero guard bits. When several fields start at the same boundary they are written in increasing h, with zero-length intervening raw fields permitted. For a bounded envelope the highest data field extends indefinitely after the last guards. This fixed construction allows finitely many nonzero bits for every tagged site. Field sums of up to three terms occupy at most two extra bits. Reading the fields with their guards reconstructs both full scalar sums exactly.

At scale j at most 1+sqrt(s_j) tag fields have started. Their *total* width is at most s_j+O(sqrt(s_j)+1), and all guards together cost O(sqrt(s_j)+1). No later tag field contains any nonzero bit of the current tag, and no raw site at scale j has any data bit past ℓ_j. Its encoded integer is at most

    C H_j (1+T_j) exp(C sqrt(log(2+T_j))).

This bound is valid also with plateaux or jumps of arbitrary length. Because T_j≤(2+K(j))^(1+√2+o(1)), applying the block quota at j(n) proves the claim for one output row. K(j)=j+O(1) recovers the arbitrary moving-window bound, K(j)=O(j^α) gives log-price exponent α(1+√2), and bounded K gives the genuine bounded-price implication. For example K(j)=O(log j) gives a power of log log n in the rank price. Nothing here establishes such centre profiles for a critical family, or rules out all such families.

The regression exhausts 3,072 signed assignments in three planted two-centre configurations. Of these, 2,672 are genuine parent rows, including 1,648 whose unencoded radial union fails B₃. All 149,632 encoded parent triples pass. It checks 20,400 cover budgets (with 1,441 nonnested changes), 97,290 exact guarded decodings and 270 bit budgets including long plateaux and abrupt jumps. The asymptotic premise is still open. The marker-free radial localization builds on CanonicalMovingWindowRawSidon.md, commit 3ff248d3ac2945682f7bb93ccf9f5973cc681050.
