# Erdős 241: representation bounds and a sparse obstruction

Status: mathematical derivations and finite diagnostics, not a completed Lean proof of the root target. The root ProofSkeleton.lean still has one explicit sorry. The sources here must not be submitted as an official root solution.

## Definitions and established local data

Let A be a finite B3 subset of the integers, with repeated summands allowed, m=|A|, D=A-A, and
R4(t)=#{(a,b,c,d)∈A⁴ : a+b-c-d=t}.
The signed-triple uniqueness already checked in W34Signed is the basic combinatorial input.

Two exact values follow from B2 uniqueness and the two-star difference identity:
R4(0)=2m²-m and R4(t)=4m-4 for t∈D excluding zero.
For t outside D, fixing one coordinate leaves at most two signed-triple orderings, so R4(t)≤2m.

The off-D coefficient 2 is the local input used by Green, Lemma 16:
https://people.maths.ox.ac.uk/greenbj/papers/number-of-squares-and-Bh%5Bg%5D.pdf
White's later autoconvolution estimate improves the resulting asymptotic coefficient to
(2/0.574636066)^(1/3), still above 1:
https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/an-optimal-l2-autoconvolution-inequality/8D109D51F271CC78EBDA2C99FB35612D

## An interval-sensitive marginal bound

Assume A⊆[L,U], H=U-L, and t∉D. Let F be the ordered quadruples counted by R=R4(t).
For x∈A define α(x)=#{F:a=x} and β(x)=#{F:c=x}.

For fixed a=x, the equation is c+d-b=x-t. Since t∉D, x-t∉A.
Signed-triple uniqueness gives α(x)≤2. Similarly a+b-d=x+t gives β(x)≤2.
Both marginals have total mass R.

The bijections swapping a,b and swapping c,d preserve F. Summing its defining equation gives
tR = 2 Σ_{x∈A} x(α(x)-β(x)).

The complementary marginals α'=2-α and β'=2-β are nonnegative and each has mass 2m-R.
Their first moments both lie between L(2m-R) and U(2m-R). Therefore
|Σ x(α-β)| = |Σ x(β'-α')| ≤ H(2m-R).
Consequently
(2H+|t|)R4(t) ≤ 4mH.

This proof uses ordered tuples, so repeated entries require no correction.
The empty-set case is immediate. For a nonempty A of diameter zero, there are no off-D tuples, so the product inequality remains valid without dividing by H.

An equivalent unordered view assigns each pair-pair representation weight pq/4, where p and q are the respective support sizes in {1,2}. Its positive and negative element weights are at most 1. Their masses are R/2, and moment difference tR/4.

A sharper version retains the complete ordered positions in A: if V_A(s) is the fractional sum of the largest s elements minus the fractional sum of the smallest s elements, then |t|R/4≤V_A(R/2). Also V_A(s)=V_A(m-s)≤H min(s,m-s). This refinement has not been formalized or used for a root asymptotic claim.

### Equality witness

A={0,1,100,210,222} is B3: its 35 unordered triples give 35 different sums.
For t=111, which is outside D, the unordered representations are
(1+210)-(0+100) and (100+222)-(1+210).
Each has four orderings, so R4(111)=8.
The interval inequality is an equality: (444+111)·8 = 4·5·222 = 4440.

## Why a uniformly smaller off-D coefficient cannot work

For each k≥2 set B=10k, M=B^(k+1), and
u_i=B^i, v_i=M+i-B^i for 1≤i≤k.
Define A_k={u_i,v_i:1≤i≤k}.

The u_i increase below or at B^k. The v_i decrease above B^k, because
v_(i+1)-v_i = 1-(B-1)B^i < 0.
Thus |A_k|=2k, min A_k=B, max A_k=M+1-B, and diameter M+1-2B.
Within either family every nonzero difference has magnitude greater than 1.
The gap between the two families is at least M-2B^k+k>1, so 1∉A_k-A_k.

### B3 proof

Suppose two three-element multisets from A_k have equal sums.
Let α_i,β_i be their u_i and v_i multiplicities on the left, and α'_i,β'_i those on the right.
Write each entry as either e or M+e, where |e|≤B^k.
Since 6B^k<M, equality forces Σβ_i=Σβ'_i.

After cancelling M, we obtain
Σ_i [(α_i-α'_i)-(β_i-β'_i)] B^i + Σ_i i(β_i-β'_i)=0.
The last sum has magnitude at most 3k<B. Reduction modulo B makes it zero.
Successive reduction modulo B gives
α_i-α'_i=β_i-β'_i=:δ_i,
because each digit coefficient has magnitude at most 6<B.

Now Σδ_i=0 and Σiδ_i=0.
The positive mass of δ is at most one: every positive unit requires both u_i and v_i on a side with only three entries.
The negative mass is at most one for the same reason.
A nonzero δ would therefore be e_i-e_j with i≠j, contradicting Σiδ_i=0.
All multiplicities agree. Hence A_k is B3.

### Exact R4(1)

For a+b-c-d=1, the same argument with two terms on each side first fixes the number of v entries, since 4B^k+1<M.
Reduction modulo B gives Σiδ_i=1, and successive base-B reduction gives the same u/v count differences δ.
The positive and negative masses of δ are at most one.
Thus δ=e_i-e_j with i-j=1.

The positive unordered pair is {u_i,v_i}, the negative pair is {u_(i-1),v_(i-1)}.
There are exactly k-1 such unordered representations and four orderings of each:
R4(1)=4(k-1)=2|A_k|-4.

Therefore no universal replacement R4(t)≤(2-ε)|A|+o(|A|), for a fixed ε>0, can hold over all B3 sets and all off-D shifts.
The diameters grow exponentially with k. This is not a counterexample to Erdős 241 and says nothing against a density-dependent or averaged improvement.

## Diagnostic replay and its limits

validation/representation-replay.py uses exact Python integers.
It checks all 314 B3 subsets of {0,...,12}, including 3080 represented off-D shifts, the equality witness, and k=2,...,12 of the sparse family.
It verifies the exact diagonal/nonzero-D values, the off-D 2m bound, and the interval-sensitive inequality.
This is finite corroboration, not a formal proof of the infinite family or root asymptotic.

validation/continuum-envelope-replay.py tests a restricted symmetric beta-density ansatz on 8192 bins.
The objective is sup_t (2+|t|)ν(t)/4, with ν the fourfold signed convolution on an interval of length one.
A numerical optimum near alpha=0.50420783 gives objective about 0.287344869 and reciprocal about 3.48013870, with the maximum at zero shift.
The computation is floating-point, discretized and restricted to one parametric family; it establishes no universal bound.
It suggests that the new interval envelope alone remains close to the known autoconvolution barrier, so research should retain additional B3 structure across many shifts.

## Next mathematical task

Derive a density-sensitive or averaged multi-shift constraint on near-saturated representation marginals.
One sharp shift admits the sparse complementary-pair construction above.
A useful root argument must explain why enough simultaneous sharp shifts cannot occur in sets of size comparable to N^(1/3), or produce a different construction disproving the proposed asymptotic.
