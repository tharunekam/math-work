# Sampling almost-all prime intervals along sibling totient-ratio centres

Paper result for the existing w28 Erdős 50 investigation, 4 December 2026. The change of variable from an inserted prime to the next landing centre transfers an almost-all prime estimate to an explicitly measured family of arithmetic parents at a single fixed real point. It gives a two-generation asymptotic and a stronger necessary condition for a finite positive derivative. The existence of such a derivative remains open in this argument.

## Setup and conclusions

Fix 0<x<1. For squarefree n write d_n=φ(n)−xn. A positive eligible node has d_n>0, A_n=φ(n)/d_n>P⁺(n), W_n=1/[d_n log²(2A_n)]. Use P⁺(1)=1. An immediate positive landing extends an eligible n by a larger prime p to an eligible np. An immediate negative landing extends n by a larger prime p to the first strict crossing φ(np)/(np)<x. For a landing m of either sign let A_m=φ(m)/|d_m| and W_m=1/[|d_m|log²(2A_m)], retaining only large A_m on the negative side. Assume a finite positive right derivative r and put c_r=e^γxr. When discussing total negative mass, assume also a finite left derivative l and write c_l=e^γxl.

Put θ=17/30 and τ=2/15. The preceding w28 note (source 8355dd725058fedb330ddb834f1085a62063b5e8, independent review fbecc751950de8076e406844f5ed9bff45a044a2) supplies the following paper inputs.

* In any fixed power annulus T^a<A_n≤T^b, 0<a<b, total positive eligible W tends to c_r log(b/a).
* In T<A_m≤T^C the total immediate positive landing W tends to c_r log C, and the analogous negative W tends to c_l log C. Omitted extreme offsets |p−A_n|>A_n/2 have finite total W, with the positive extreme restricted to eligible children and the negative extreme to A_m≥2.
* On a row based at A=A_n the ratio W_m/W_n for u=|p−A| is
    f_±(u)=[log(2A)/log(2A(A±u−1)/u)]²/u.
  When A^α≤u≤A^β for fixed 0<α<β<1, write t=log u/log A. Then log A_m=(2−t)log A+O(1). Partial summation gives the ordinary row constant μ(I)=∫_I dt/(2−t)² on an exponent interval I=[α,β] wherever the prime counts at lengths z in [A^α,A^β] are (1+o(1))z/log A and ordering allows all its primes. It gives the uniform upper bound ν(I)+o(1), ν(I)=∫_I 2dt/[t(2−t)²], on every such row. For exponents >θ the unrestricted prime asymptotic holds at every centre. The preceding paper handles the endpoint 1, the ordering restriction on negative rows, and passage to θ.
* With C>1 and θ≤η<1 the far landing mass A_n^η≤|p−A_n|, T<A_m≤T^C tends on either sign to c_r log C [1−1/(2−η)]. Thus no left tangent is needed to evaluate these far negative rows, although one is needed to subtract them from the total negative mass.

For a two-step path k→n=kq→m=np put B=A_k, A=A_n, s=log(q−B)/log B, t=log|p−A|/log A. Only immediate positive k→n is permitted, while n→m may have either sign. If J=[s₀,s₁]⊂(θ,1) and I=[α,β]⊂(τ,θ] are fixed nondegenerate intervals with

    2−2s₀ < (2−s₀)α,                                                (1)

then, on either sign separately,

    ∑_{s∈J, t∈I, T<A_m≤T^C} W_m → c_r log C μ(J)μ(I).             (2)

For τ<η≤θ and C>1 write H_± for the W of immediate landings of the indicated sign with 0<|p−A_n|<A_n^η and T<A_m≤T^C. Set

    L(η)=1/(2−η)−(1/2)log(θ/η).

The resulting one-sided and two-sided bounds are

    liminf H_+ ≥ c_r L(η) log C,
    liminf H_− ≥ [c_l−c_r+c_r L(η)] log C.                           (3)

In particular at a finite two-sided derivative d>0, each sign at η=1/5 has lower bound

    [5/9−(1/2)log(17/6)] e^γxd log C > 0.                            (4)

Positivity follows from e^(10/9)>1+10/9+(10/9)^2/2+(10/9)^3/6>17/6. The increasing function L also gives a positive bound for every η in (η₀,θ] with L(η₀)=0, η₀≈0.18792858. The existing moving-cylinder and antichain arguments then give, for 1<C<2−η with L(η)>0, an antichain in the union and ω(log T) distinct landings on each sign. In particular C may range up to, but excluding, 9/5 at the fifth-power exponent 1/5. These statements impose no sibling requirement across signs.

## Spacing and sampling lemma

Fix one eligible starting node k with parameter B→∞. For J as above put v=q−B∈[B^s₀,B^s₁]. Each such q is an allowed prime and n=kq is eligible for large B. Exact algebra gives

    A=B+B(B−1)/v.

Divide the v-range into blocks V≤v<2V, clipping at endpoints. There are O(log B) blocks. On a full or clipped block A is comparable to X=B²/V, with constants independent of the block and B. For any two distinct admissible integers q_1,q_2 in a block their A-values are spaced by at least cD, D=B²/V². Indeed |dA/dv|=B(B−1)/v²≥cD. Also D→∞ uniformly since s₁<1. By the strict slack in (1), for some κ>0 one has

    D ≤ X^(α−κ)

uniformly on all the blocks. This follows since (2−2s)/(2−s) decreases in s and log V/log B≥s₀ up to O(1/log B). This is the source of regularity for the sampled arithmetic centres.

On each block build a geometric grid of lengths z with consecutive ratio 1+1/log B, from c₁X^α up to c₂X^β, using sufficiently small/large fixed constants to bracket [A^α,A^β] for every A in the block. Add the endpoints if necessary. There are O(log²B) lengths. At each fixed z call a sampled A bad on the plus or minus side if the count of primes from A to A±z, taken positive, differs from z/log A by more than z/log²B times a sufficiently large fixed constant. Endpoint conventions change a count by O(1). If A is bad, every integer starting position j within c'D of A (plus case) or A−z (minus case) gives a bad ordinary forward interval of length z, now with a smaller fixed constant. Shifting endpoints changes the count by at most O(D+1)=o(z/log²B). For the negative case log(A−z)=log A+O(z/A), and for j in either neighbourhood log j−log A=o(1), giving a negligible main-term shift. All these j lie in [cX,C'X] for absolute constants, and the neighbourhoods for different q at a fixed z and sign are disjoint if c' is small. Each neighbourhood contains ≫D integers.

Guth and Maynard, Corollary 1.4, bounds the number of exceptional integer starts on each of O(1) dyadic intervals covering [cX,C'X] by O(X exp(−c(log X)^(1/4))) at any of these lengths. Its length range holds with fixed slack since α>2/15 and β≤17/30<0.99. Its error O(z exp(−c(log X)^(1/4))) is smaller than the exceptional threshold. Therefore the number of bad sampled q on the block for either sign and any grid length is at most

    O((X/D) log²B exp(−c(log B)^(1/4)))
      = O(V log²B exp(−c(log B)^(1/4))).

This estimate even allows all integers q. For each prime q so removed, W_n/W_k ≪ 1/V by the exact row formula. Summing over blocks, the removed W is o(W_k), uniformly as B→∞; the exponential beats the resulting powers of log B. For the remaining centres, monotonicity of the two positive counts in z and the grid ratio give N_±(A,z)=(1+o(1))z/log A simultaneously on [A^α,A^β], uniformly. The largest prime of n is q≈B, whereas A/B≫B^(1−s₁), so all second-row primes with u≤A^β are larger than q. The positive ones are eligible and the negative ones are first crossings. Partial summation against f_± gives μ(I)+o(1) on the remaining rows. On the deleted rows the general upper bound ν(I)+o(1) still applies.

## From one grandparent to the full annulus

Mark a positive eligible parent n if it arose immediately from a positive eligible k by an offset exponent s∈J. The uniqueness of the last inserted prime makes this a class of nodes, with no multiplicities. Its W in any fixed annulus T^a<A≤T^b tends to c_r log(b/a)μ(J). To see this, use the all-starting-point estimate on the preceding rows at B, valid for s∈J⊂(θ,1). In a bin [j,j']⊂J, the map log A=(2−s)log B+O(1) traps the grandparent in the outer exponent interval (a/(2−j), b/(2−j')) and contains the inner interval (a/(2−j'), b/(2−j)); shift the endpoints by a fixed ε to absorb O(1) and then let ε↓0. A fine partition ensures nonempty inner intervals. The two grandparent mass limits differ from c_r log(b/a) by O(j'−j). Multiply by μ([j,j']) and sum, then let mesh shrink. This is the same annulus calculation as in the preceding paper, now used to identify the marked parent class.

Among the marked parents in T^a<A≤T^b, the bad weight from the sampling lemma is o(1): their grandparents are confined to a fixed larger power annulus in B, whose W is O(1), and the removed weight per grandparent is o(W_k) uniformly. This statement works for each fixed pair I,J satisfying (1). Good marked parents therefore have the marked-class annular limit, and their complement in all eligible parents has limit c_r log(b/a)[1−μ(J)].

Apply the same inner and outer annulus argument to the next step, splitting I into fine exponent bins. On good marked parents the second-row ratio has the ordinary limit uniformly on every fixed bin (the grid already covered all lengths in I). On the complement its limsup is bounded by ν for every bin. The possible bin-boundary prime at a nonzero exponent costs O(A^(−α)) per parent and does not affect the limits. Consequently the good marked contribution satisfies (2); re-inserting the negligible bad marked contribution preserves (2) by the uniform ν bound. For the total second-row mass within I, the upper estimate is

    c_r log C {μ(J)μ(I)+[1−μ(J)]ν(I)}.                                (5)

The fine-bin transfer error is O(mesh) times a bounded sum of μ- and ν-integrals. Neither the sampling lemma nor this transfer assumes that arbitrary parents avoid exceptional prime intervals.

## Optimize the preceding row separately on each second-row bin

For a bin I=[α,β]⊂[η,θ] define σ(α)=2(1−α)/(2−α). One has σ(α)≥σ(θ)=26/43>θ, so J can approach (σ(α),1) through compact subintervals above θ while maintaining (1). Its μ-mass tends to

    ∫_{σ(α)}^1 ds/(2−s)² = α/2.

In (5) we may let J approach this interval after taking the T-limsup, since μ(I)≤ν(I). Summing the resulting inequalities over a fixed partition of [η,θ] and then refining gives a total mass upper bound divided by c_r log C of

    ∫_η^θ [(t/2)+(1−t/2)(2/t)] dt/(2−t)².

This optimization uses a different proven regular class at each bin and never presumes independent successive offsets. Add the all-starting-point far total 1−1/(2−θ) above θ from the preceding paper. The total upper bound for offsets at least A^η is 1−L(η), because

    [(t/2)+(1−t/2)(2/t)]/(2−t)² = 1/(2−t)² + 1/(2t).

(The identity is equivalent to cancellation after putting both sides over t(2−t)².) Subtraction from the two separately known total annular masses proves (3), hence (4). Since |d_m|log m→∞ at a finite two-sided derivative implies W_m log A_m→0, (3) gives ω(log T) distinct landings on each sign. The growth A_m≫A_n^(2−η) on close edges gives the antichain when C<2−η, as in the preceding note.

## Why iteration of these row bounds does not close the proof

Here is a scale-invariant continuum model of the weight equations. It is a test of what follows from those equations, without representing actual primes. At every positive parent give a prospective positive row and a terminal negative row, each with marginal transition weight K(t)dt/(2−t)². Take K(t)=1 on [τ,1], and fix 0<a<b<τ. Set K(t)=λ(2/t) on [a,b], with K=0 elsewhere. By taking a sufficiently small at fixed b, the integral of 2/[t(2−t)²] on [a,b] exceeds 1/(2−τ). Choose λ∈(0,1) to make that added integral exactly 1/(2−τ). Each row then has total weight one, satisfies the ordinary law on every interval above τ, and satisfies every stated Brun–Titchmarsh upper bound. In particular it obeys (2) on every conditional history, a stronger regularity property than (2) itself.

Take the positive scale measure to be Lebesgue measure on z=log log A, extending z over the real line. A step sends z to z+log(2−t). Translation preserves Lebesgue measure. A normalized homogeneous transition therefore returns that same measure on positive landings and on the separately counted terminal negative landings; a power annulus has the stipulated mass proportional to log C. The t-law is supported away from zero on its active intervals. In the leading logarithmic recurrence log d' = log d + t log A, positive-path defects can grow indefinitely, so a mere requirement of eventual defect growth cannot exclude this model. The model has no integer arithmetic, no claim of a prime realization, and makes no assertion about a finite derivative of the Euler law. It proves that repeating just these annular weight, uniform far-row, and upper-sieve inequalities, even with conditional ordinary behaviour above τ on the entire history, leaves consistent nonzero two-sign flow. New arithmetic information at smaller offsets or another constraint on the actual parent measure is needed to decide the derivative question.

Primary inputs: L. Guth and J. Maynard, “New large value estimates for Dirichlet polynomials”, Corollaries 1.3–1.4, https://arxiv.org/html/2405.20552v2#S1 ; H. L. Montgomery and R. C. Vaughan, “The large sieve”, Theorem 2, https://doi.org/10.1112/S0025579300004708 . The Euler-tree inputs and their exact hypotheses are identified above. No formal proof or claim of priority.
