# Bounded-capacity concentration for separated-scale template packing

2026-12-04. Written mathematical result, not the parent limit theorem. Input fd59cb80f31b53ae1dce3079d1763ef562b4fed0. Reuse weighted_template_count from the now successfully checked PatternCapacity module and the actual Ramsey attainment and finite clique thresholds from Support. Let K=k-1, W(x,y)=R(x+1,y+1)-1, and a finite admissible weighted template satisfy (12),(13) of PatternBlockPacking.md. All x_i,y_i are positive and at most K. Write M=max_i W(x_i,y_i) (0 for an empty template), total B=sum_i W(x_i,y_i), and h=R(ceil(.95k),ceil(.95k))-1. No restriction on the number of patterns or on repetition.

## Exact weighted mass lemma

For any subset A with x_i>=a, y_i>=b and W_i<=U, and integers r,s with ra>K, sb>K, the checked weighted template count gives

    sum_{i in A} W_i <= U*(R(r,s)-1).                   (22)

This is valid for arbitrary nonnegative weights bounded by U as well. It combines the finite threshold and a pointwise sum estimate; no random coloring of the interface is assumed. The new Lean draft proves this finite lemma plus two useful specializations; it is not yet kernel checked.

## Concentration at the deletion budget (all sufficiently large k)

Set T=2^(k/20). Let H be the blocks of weight >=T. If x<k/200 then by the elementary Ramsey binomial bound
    W(x,y) <= binom(k+floor(k/200)-1,floor(k/200)).
For x=0 this is trivial; positive x uses the binomial bound and monotonicity, since y<=K. The upper exponential rate is at most (1/200) log_2(201 e) < .05. Indeed binom(n,j) <= (en/j)^j and j=floor(k/200). The symmetric estimate holds for y. Hence for sufficiently large k each H block has x,y>=k/200. A red or blue clique of 201 such template vertices would have sum of the corresponding caps >K. Thus |H| <= C_H=R(201,201)-1, independent of k. Its total weight is <=C_H M.

For the remaining blocks with x,y>=5, use (22) with r=s=floor(K/5)+1 and U=T (or its ceiling for integer weights). The elementary upper bound R(r,r)<=4^(r-1) gives total <=2^(.45k+O(1)).

For the remaining blocks with min(x,y)<=4 and max(x,y)>=16, split into the high-red set x>=16, y<=4 and the high-blue set y>=16, x<=4. For high-red, (22) with r=floor(K/16)+1, s=k and a=16,b=1 bounds the count by R(r,k)-1. Each block's weight is at most binom(k+3,4), since x<=K and y<=4. The symmetric estimate applies to high-blue. Thus their total is at most
    2*binom(k+3,4)*binom(k+floor(K/16)-1,floor(K/16))
    = 2^((log_2(17e)/16+o(1))*k).
The exponent log_2(17e)/16 is about .346, below .475. The polynomial bound follows from R(k,5)<=binom(k+3,4). Both caps positive is necessary for the s=k threshold.

The remaining low-weight blocks have 1<=min(x,y)<=4 and max(x,y)<=15. Denote their total weight by B_0. Each weight <=R(5,16)-1<=binom(19,4)-1=3875. The three classes partition all blocks. Therefore

    B <= B_0 + C_H M + 2^(.45k+o(k)).                  (23)

The classical random coloring lower bound gives h>=2^(.475k-o(k)), so if M=o(h), then B-B_0=o(h). In particular, for any sequence of templates with B>=h and M=o(h), there must be at least (1-o(1))*h/3875 bounded-cap blocks. This replaces the earlier weaker 2^(.375k-o(k)) bound on merely small blocks by an Omega(h) bound on blocks of uniformly bounded capacities. If a proposed construction were to beat h by a fixed positive relative margin while M=o(h), deleting every block outside the bounded-cap class would still beat h for large k (constraints are hereditary). At an actual critical graph B<=h already, so this is a restriction on search, not an assertion of a violating template's existence.

## Sharpening along a near-limsup deletion scale

Let L=limsup_{n->infty} log_2 R(n,n)/n, in [.5,2]. Choose m_j -> infinity attaining L and k_j=ceil(20 m_j/19). Use deletion budget h_j=R(m_j,m_j)-1 (not necessarily exactly ceil(.95 k_j); rounding changes m by at most one, and we do not assume adjacent ratios). Then log_2 h_j=(.95 L+o(1))*k_j. All bounded-cap blocks with x,y>=2 have cardinality at most R(floor(K/2)+1,floor(K/2)+1)-1, by the checked weighted census. Their weight is uniformly <=3875. Hence their total is at most 2^((L/2+o(1))*k_j)=o(h_j), using the definition of limsup as an eventual upper bound on the smaller diagonal sequence. The prior heavy and intermediate error estimates also are o(h_j), since L>=.5. Consequently on this chosen sequence, if M=o(h_j), all but o(h_j) of the mass is from caps (1,j) or (j,1), 1<=j<=15. These blocks are exactly monochromatic cliques or independent sets of size j, because R(2,j+1)=j+1. A robust exceeding-budget construction with no macroscopic block could be reduced to bounded one-color clone groups, by discarding other blocks.

This sharpening chooses m along a limsup sequence, not k. It does NOT assert h_j=o(R(k_j)) or use the balanced-pattern obstruction (which chose k along a limsup). Do not combine these subsequence claims without proving simultaneous scale control.

## What this rules out and what remains

Searching for many moderately large genuinely two-sided inner Ramsey blocks cannot fill the deletion budget unless a bounded number of macroscopic blocks account for it. In the no-macroscopic-block alternative, the main mass is already in bounded-cap blocks; there is no exponential gain from internal Ramsey block amplification. Along the specified deletion limsup sequence the blocks can be reduced further to one-color clone groups. The outstanding issue is to produce a macroscopic asymmetric block or a correlated near-threshold singleton/clone template with a strict gain over the original deleted vertices. The concentration result is not an upper bound on the unrestricted extension optimum independent of the maximum-order assumption, nor does it prove convergence, a value, or a new diagonal asymptotic rate.

## Evidence

Hosted run 47349937656 successfully compiled Support, SpliceCovariance, VertexPatternReplacement, and PatternCapacity at exact input fd59cb80f31b53ae1dce3079d1763ef562b4fed0, with 25 total expected and observed axiom audits (4+3+5+13), zero Lean warnings/errors and only allowed axioms. PatternCapacity promoted unchanged (including its historical header). Source and receipt blob IDs for the 14 initial pairs match the immutable inventory; the key attainment, cloning, deletion, common-neighborhood, coupled-moment and Support source SHA-256s were independently recomputed and match their recorded hashes. Receipts inspected at this input. No independent subagent tool is available. The new finite mass draft is sent to the same pinned checker and remains unverified until a successful readback. No full official check or upstream filing.
