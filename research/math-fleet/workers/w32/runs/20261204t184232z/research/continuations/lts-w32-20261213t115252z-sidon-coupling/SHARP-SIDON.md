# Sharp binary growth and actual nonseparable coupled Sidon masks

RESEARCH_ONLY. Exact target Erdos661.erdos_661 remains open. This scope concerns nonseparable digit alphabets and adjacent-symbol coupling, not the live generation 162 rectangular-residue energy/checker repair. It uses the previous quotient-tree principle but replaces the rational exponent 7/9 by the sharp binary exponent and proves a new extension to arbitrary directed-Sidon alphabets.

## 1. Sharp binary exponent, with a short analytic proof

Put b=log(3)/log(4), so 1/2<b<1 and r=2b lies in (1,2). For nonnegative a,c,d,e,

    max(ac,de)^b + (ae)^b + (dc)^b >= ((a+d)(c+e))^b.    (1)

This exponent is optimal by taking all four weights equal to one: the left side is 3 and the right is 4^b.

Proof. By continuity assume positive weights, and simultaneously exchange the two symbols on both sides if needed so ac>=de. Divide by (ac)^b and put u=d/a, v=e/c; then uv<=1. The difference to be proved nonnegative is
    F(v)=1+u^b+v^b-(1+u)^b(1+v)^b, 0<=v<=1/u.
For v>0 the sign of F'(v) is the sign of ((1+v)/v)^(1-b)-(1+u)^b, a strictly decreasing expression. Therefore the minimum occurs at an endpoint. At v=0 use (1+u)^b<=1+u^b (subadditivity for 0<b<1). At v=1/u multiply by u^b to obtain the equivalent assertion
    1+u^b+u^(2b)>=(1+u)^(2b).
Here is an analytic proof of the endpoint, replacing the previous 120-coefficient certificate for 7/9. Let x=|log(u)|/2. Divide by u^b. The inequality becomes
    (2 cosh x)^r - 2 cosh(r x) <= 1.
For x>0 the function t -> log(sinh(t x)) has second derivative -x^2/sinh(t x)^2<0 for t>0. Concavity on [1,2] gives
    log(sinh(r x)) >= (2-r)log(sinh x)+(r-1)log(sinh(2x)),
or sinh(r x) >= sinh(x)(2 cosh x)^(r-1).
Thus the derivative of G(x)=(2 cosh x)^r-2 cosh(r x) is
    2r[(2 cosh x)^(r-1)sinh x-sinh(r x)] <= 0.
G is continuous at zero and G(0)=2^r-2=1. This proves the endpoint for every u>0; u=0 follows by continuity. The only calculus inputs are the elementary derivatives of sinh, cosh and log, and concavity from the second derivative. In particular there is no floating-point certificate needed for the sharp exponent.

The same exponent holds for arbitrary two-element supports in an odd prime field (at most one repeated difference class, as in the preceding continuation), and tensor induction for separated binary products retains the same exponent. In particular for the preceding four-digit buffered separable masks, its high-rate obstruction improves from theta>9/10 to theta>1/(2(2b-1))=log(2)/(2 log(3/2)), approximately 0.85476, at log P<=(1+o(1))k log k. This is an improvement of a restricted obstruction, not an upper bound for the balanced root.

## 2. Nonseparable directed-Sidon weighted growth

Let D be a finite subset of an additive abelian group such that the ordered pairs of distinct elements have distinct nonzero differences. For arbitrary weights x_i,y_i>=0 on D (zeros permitted, no product structure), the exact max-convolution is
    S_D=max_i (x_i y_i)^b + sum_(i!=j)(x_i y_j)^b.
Then
    S_D >= ((sum x_i)(sum y_i))^b.                 (2)

Proof by merging. Merge any two labels i,j into one label with weights X=x_i+x_j, Y=y_i+y_j, leaving all other weights unchanged. Compare the displayed abstract expression S before and after the merge; the quotient labels are abstract and need not themselves come from an additive group. Write M=max_l(x_l y_l)^b, U=(x_i y_j)^b+(x_j y_i)^b. The new diagonal maximum is at most max(M,(XY)^b)<=M+U, by (1) and U>=0. All off-diagonal terms involving the merged label are at most their former sums, since (x_i+x_j)^b<=x_i^b+x_j^b and likewise for y. Terms involving only unmerged labels are unchanged. Thus merging cannot increase S. Repeat until one label remains. This proves (2). Sharpness for every D with at least two symbols follows by weights supported on a common pair. No assumption of independent quotas is involved. The same argument works if the only repeated difference is a single translated class matching disjoint pairs; align labels along that matching and append zero weights for unmatched endpoints.

The quotient-tree or descending digit induction now gives |A-B| >= (|A||B|)^b for arbitrary actual submasks of a common directed-Sidon digit family as below, including arbitrary nearest-neighbor or global constraints on the words. At each peeling step use the maxima of cardinalities across children with the same difference residue, and sum only over distinct residue differences. No addition of overlapping same-residue vector sets is used. At the last digit the same inequality applies in the actual Gaussian integers. Hence for balanced size n and positive squared norm bound X,
    K >= n^(2b)/(4 max_(1<=L<=X) tau(L)).             (3)
Here K is the actual attained complete squared-distance palette; tau is the ordinary divisor function. This applies to the nonseparable four-symbol directed-Sidon family, not merely the previous Cartesian binary product. At log X<=(1+o(1))k log k and n>=4^(theta k), the classical elementary maximal divisor bound (proved in the previous continuation) excludes theta>log(2)/(2 log(3/2)). For q-symbol alphabets it excludes theta>(log 2)/((2b-1)log q) at n>=q^(theta k). Below those thresholds the estimate is inconclusive.

## 3. Actual balanced construction and distinct-prime height

Take Gaussian primes gamma_1,...,gamma_k with odd rational split-prime norms p_j, h_j=conj(gamma_j), consistent orientations for repeated p_j, and P=product p_j. Write W_j=product_(l<=j) gamma_l * product_(l>j) h_l for 0<=j<=k. All |W_j|=sqrt(P). Take the same q-symbol indexing at every position, but allow actual local Gaussian alphabets C_j to vary. For j>=1 require their ordered nonzero differences to be distinct modulo h_j; for C_0 require distinct actual ordered nonzero differences. The directed-Sidon property entails distinct digit residues.

For a chosen word set T, form A={sum_(j=0)^(k-1)c_(j,t_j)W_j:t in T}, B=A+W_k. Mod h_k, A is zero and B is nonzero, hence disjoint. Word evaluation and difference-word evaluation are injective: compare two distinct words (or difference words), choose maximal position j where they differ, cancel the common product of h_l for l>j, then reduce mod h_j. Lower terms vanish, gamma factors are units, and the local residue difference is nonzero. If j=0 simply cancel W_0. Consistent orientation or distinct primes makes every gamma factor coprime to every h. It follows that actual mixed difference vectors are in bijection with the attained formal difference words, translated by -W_k; equal nonzero local differences uniquely determine ordered symbols, while a zero digit means any common symbol. This is not a bijection for scalar norms.

For arbitrary split primes p_j>=13 choose residues {0,1,4,6}, whose six positive differences are exactly 1,...,6. For p_j>=7 use {0,1,3} with differences 1,2,3. These embed in the prime residue field without collisions (p>2*max difference). To obtain noncollinear Gaussian digit sets, replace the last rational representative by itself+h_j, or a corresponding Gaussian integer representative; at j=0 choose any fixed noncollinear actual Sidon digit set. These representatives have magnitude O(sqrt(p_max)+1); physical radius R<=sqrt(P)(1+O(k sqrt(p_max))). All points lie in the disk of that radius and log X<=log P+O(log k+log p_max), X=4R^2. At the unpadded distinct-prime blocks [Y_j,Y_j^2] of the previous continuation, chosen with arbitrary multiplicative separation, the prime number theorem in 1 mod 4 gives log P<=(1+o(1))k log k, log p_max=O(log k), growing sum(log p/p), and R/P->0 at block endpoints. This infinite construction does not rely on infinitely many primes of the form a^2+1; the finite experiments happen to use that form. The raw norm spectrum need not be primitive in the arbitrary-prime infinite family, but (3) and the vector bound concern actual distances regardless of a common factor.

The finite configurations use gamma_j=a_j+i, C=triangle {0,1,i} or nonseparable four-point {0,1,i,2+2i}; control C is the line {0,1,2} or unit square. For a>=6 with p=a^2+1 prime, the triangle and four-point alphabet are directed-Sidon mod h: the latter six positive residue differences are 1,a,a-1,2+2a,1+2a,2+a, all distinct, positive and <p/2. All primes in the experiment have been independently verified by trial division. The unit square is not directed-Sidon; the control is not used in the Sidon theorem.

## 4. Exact coupled-word automata

For full words there are exactly (q(q-1)+1)^k mixed difference vectors and n=q^k points per color. For proper words T={t: t_j!=t_(j+1)}, n=q(q-1)^(k-1). These masks are genuinely coupled, not full independent alphabets.

A nonzero digit determines the ordered pair (a,b), a!=b. A zero digit can use any currently feasible diagonal pair (c,c). Keep the set of all feasible last pairs for a given formal difference word. After a nonzero digit the state O is a singleton off-diagonal. After a zero it is a subset of diagonal labels; Z_s denotes a subset of size s. Only the size matters by permutation symmetry. From O the next nonzero choices are (q-1)^2-(q-2)=q^2-3q+3, since the two coordinates must change and diagonals are excluded. A zero yields Z_(q-2). From Z_s a nonzero pair (a,b) is possible iff at least one of its s labels avoids both a and b. The number is (q-1)(q-2) for s=1, q(q-1)-2 for s=2, and q(q-1) for s>=3. A further zero yields Z_(q-1) when s=1, otherwise Z_q. Start with Z_q of count 1, an artificial state giving all first digit options for q>=3.

For q=3, with counts ordered (O,Z1,Z2,Z3),
    O'=3 O+2 Z1+4 Z2+6 Z3,
    Z1'=O, Z2'=Z1, Z3'=Z2+Z3.
For q=4, with counts (O,Z2,Z4),
    O'=7 O+10 Z2+12 Z4, Z2'=O, Z4'=Z2+Z4.
Their totals are EXACT actual mixed difference-vector counts, by the evaluation injection. These recurrences count each attainable difference word once, NOT each pair of symbol words. A state carries the complete feasible last-pair set, so adjacency compatibility with the entire prefix is guaranteed.

For q=4, just the nonzero words already give 12*7^(k-1) vectors. Thus in the unpadded distinct-prime regime the norm bound implies K/n >= (7/6)^(k+o(k)). Even arbitrary sparse coupled quotas were covered at the higher density threshold in (3); the explicit proper-word family has density exponent log(3)/log(4) below that threshold and is now excluded by its actual vector count. For q=3 the exact matrix has characteristic polynomial t^4-4t^3+t^2-2t-2, Perron root rho in (3.90,3.92), and the initial/final vectors yield V=Theta(rho^k) (primitive nonnegative matrix). In particular rho<4. The max-divisor bound alone at the unpadded height does NOT rule out the ternary proper masks: it gives only an exponentially decreasing lower bound for K/n at the leading maximal divisor rate. At repeated-prime or padded log X=O(k) height they are excluded by the same bound. The unpadded ternary case remains a precise unresolved construction regime, not a positive asymptotic result. The finite scalar palettes are all far above the checkerboard control.

The q=4 characteristic polynomial is t^3-8t^2-3t-2, Perron root about 8.386. The simpler 7^k lower bound above needs no spectral theory. For q=3 the graph of the matrix is strongly connected and has loops, hence primitive; the displayed polynomial has its Perron root in (3.90,3.92), as shown by the exact equations: for positive eigenvalue t>1, O=t Z1=t^2 Z2, Z3=Z2/(t-1); hence t=3+2/t+4/t^2+6/(t^2(t-1)), whose right side strictly decreases on (1,infty). The endpoint signs establish the claimed bracket. This avoids relying on Descartes' rule.

## 5. Independent computation and boundaries

experiment.js implements the full feasible-last-pair subset automaton, generates actual coordinates, and enumerates all mixed edges with BigInt. replay.py independently generates words by Cartesian product and filters proper words, directly multiplies Gaussian weights, computes a vector histogram then its norm histogram, separately replays both pinned directions, and uses the grouped transfer recurrences. All 32 complete configurations (2,677,348 mixed edges in each implementation) agree in canonical results, including full vector and norm counts, primitive gcd, subperiod radius, pinned extrema, and a rolling spectrum digest. The independently reordered Python JSON Git blob is 4264b1b727ee7a6d211acd77d3c16c8d1084382f, identical to the actual remote results.json blob; SHA256 fccde120020e58841847097f7ef170dc1d6f2e4ec7fd813f91be8642c2237789. All configurations are primitive and subperiod. No tested Sidon construction beats even its same-radix square/line controls; for the largest n=972, repeated norm 37 yields K=510786 and separated blocks K=538439, versus compact checkerboard K=354. Separated masks mostly have injective pins. The ternary proper cases have at most double pinned multiplicity; no root-scale gain observed. Distinguish V (actual vector count) and K (actual scalar count) everywhere.

Review: rederived the derivative sign, endpoint normalization, concavity and sharpness; checked merging with a diagonal maximum attained outside the merged pair, zeros, and off-diagonal subadditivity. Checked the prime quotient indexing j and the final bottom digit, no infinite a^2+1 prime assumption, state transitions for both q=3 and q=4, and the sign and rate comparison for the divisor bound. Review and separate-language replay are by the same worker, not an external reviewer. Controls are chosen by the worker and not identical physical radius; no global optimum or historical novelty is claimed. The Lean interfaces are staged research-only, not compiled in this continuation; no local Lean and generation 162 retains the aggregate checker. No official root acceptance, proof digest, PR or publication eligibility.
