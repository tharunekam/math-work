# A universal exact-precision finite core and enlarged order selector

Generation 12, exact Sun target. This is a deterministic local compatibility theorem for every input, not a representation theorem. It resolves the finite-core compatibility problem for all 4807 inert primes 3<p<=100000 without presupposing an initial compatible cell, and combines that core with an unbounded selected family. It uses two exponent coordinates in the finite core and one in the growing part.

## 1. Joint prime-block criterion

Use the physical rectangle and admissible shapes of bilinear-pointwise.md, with s=u*9^b+v*25^d, u,v in {1,4,16}, b>=2. Let P be any finite set of inert primes p>3. For each p set h=ord_p(9), j=ord_p(25), q=P^+(lcm(h,j)), H=q^v_q(h), J=q^v_q(j). Both orders are odd divisors of (p-1)/2 and are >1 (p does not divide 8 or 24). Let L0=lcm(9, all h,j). The q-block consists of the pair of CRT residues b,d modulo q^E, where q^E exactly divides L0.

At 3, if n=1 mod 3 choose d mod 9 so that v*25^d=n-9 mod 27; otherwise choose any d mod 9. This is possible since 25 has exact order 9 mod 27 and generates the nine residues 1 mod 3. As b>=2, the residual has v3=2 in the first case and v3=0 otherwise. In the q=3 block choose d subject to this restriction, then b. For p assigned to q=3, h is a pure power of 3; for each fixed d at most one b class mod h collides. Thus the fraction of forbidden b in this block is at most 1/h.

For q>=5 expose the two residues in increasing order of q. All components of h,j at other primes are then already fixed for any p assigned to q. The values of the two terms, as the q-block varies uniformly, range independently and uniformly over cosets of subgroups of F_p^* of sizes H,J. Their multipliers are squares, since both bases and u,v are squares. The collision probability is <=1/max(H,J) by fixing the smaller-order term and solving for the larger one. It is also <=C_p(H,J)/(HJ), where C is the maximum number of solutions a+b=N with a,b in any square cosets of those subgroups. This maximum includes every input and every earlier choice.

Suppose a rational upper bound f_p on each such forbidden fraction is certified, with f_p=1/h for q=3, and G_q=sum_{p assigned to q} f_p<1 for EVERY block. Conditional on every choice in earlier blocks, the union bound leaves positive mass in the next block. Hence a joint CRT residue pair b0,d0 mod L0 exists for EVERY n and shape, with v3(n-s) in {0,2} and p not dividing n-s for all p in P. This is a deterministic finite local theorem. Selecting one pair gives >=c_P BD lifts in every sufficiently large physical rectangle, with c_P>0 independent of n. No assumption on statistical independence between primes within a block is made.

## 2. Exact square-coset maximum in linear arithmetic work

For H<=J (interchange the two terms otherwise), let A,B be the unique subgroups of orders H,J of the cyclic group F_p^*. Thus A is a subgroup of B and both consist of squares. Multiplying the equation by the inverse of the first coset multiplier normalizes the first coset to A, leaving the second coset a square coset of B. The normalized right side N is arbitrary. N=0 has no solution because -1 is a nonsquare. For nonzero N, it suffices to use one representative of each coset of A in F_p^*: scaling by an element of A preserves A and every coset of B.

For each such representative N, make a histogram of the B-cosets containing N-a, a in A, omitting zero and nonsquares. Its largest bucket, maximized over the (p-1)/H representatives, is exactly C_p(H,J). This is not a random sampling estimate. There are (p-1)/H * H = p-1 histogram probes, after constructing a coset labeling of the squares. H=1 can use the bound 1 directly. The restriction to square cosets is essential: nonsquare cosets could admit the zero right-hand side with many collisions.

## 3. Certified universal finite core through 100000

Take P={p prime: 3<p<=100000, p=3 mod 4}. The exact scripts compute orders, largest prime factors and rational sums. First compute rough sums using 1/h at q=3 and 1/max(H,J) otherwise. For each q!=3 with rough sum >=3/4 refine every member to the exact histogram bound. All other rough bounds remain valid.

Two implementations agree:
- 4807 primes, 1501 blocks, 648 exact histogram bounds;
- largest final G_q = 5138270/5764801 < 1, at q=7;
- G_3 = 9100/19683;
- largest assigned q is Q=49919.

The first uses SymPy order/factorization/primitive roots and cyclic exponent labels. The second uses its own sieve, trial factorization, order reduction by modular powers, explicit subgroup orbits, and no external library. Both use exact Fraction arithmetic for the sums. The second asserts every bound and the reported counts. The saved transcripts are from the executed scripts. The exact maxima are computed only where required; other bounds are conservative.

Consequently, for every integer n, every u,v as above, there are positive exponent pairs with b>=2 such that v3(n-s) is 0 or 2 and every inert prime 3<p<=100000 is coprime to n-s. In the sufficiently large physical rectangle the same holds for a fixed positive fraction of cells. For physical residuals these conditions make all inert weights at p<=100000 at least 1 at arbitrary prime-power precision (at 3 require precision >=3). This proves compatibility, not that n-s is a sum of two squares: larger primes are unrestricted. The constant and threshold can be enormous; no claim of a useful finite representation interval is made.

## 4. Growing exact-precision core with arbitrary cofactors

The finite core can be combined with genuinely larger families of selected high-q orders, including orders not of the generation-11 shape. Let ell=log log X, T=ell/12, U=floor(ell/100). For q>Q an odd prime <=T, retain the generation-11 family J_q of orders q^a r (a=1,2; r odd <=R_q), where R_q=max(1,floor sqrt(log(2q+1)/(8 log 9))). Also select:

(A) every inert p>3 whose order h=ord_p(9) has largest prime q, h=q^a r with (q,r)=1, q^a<=U, and p<=q^(2a)/(8a^2). No separate restriction on r is imposed;

(B) every inert p>3 with h=q^a, 3<=a<=floor(q^(1/(8 log 9))), q^a<=U, if R_q>=2.

Let S be the union of P, the retained generation-11 high-q primes, and (A),(B). Generation-11 primes with q<=Q outside P are not asserted selected; this is a finite difference, not a superset of the whole old selector. Both new families grow, and (B) adds infinitely many distinct primes never selected by generation 11: for each sufficiently large prime q=3 mod 4, Phi_(q^3)(-3)=sum_{i=0}^{q-1}(-3)^(i*q^2) is 3 mod 4, positive, and divisible by an inert prime p. It is not divisible by q since the geometric sum mod q is ( (-3)^(q^2)-1 )^(q-1) !=0; nor by 3. The inert divisor has order q^3 for -3 (otherwise it divides q), hence order q^3 for 9. Such q enter the new family once U>=q^3.

First apply section 1 to P, select one residue pair b0,d0 mod L0, then choose d in that fixed progression inside the physical interval. Fix d for the remaining selection of b. Let

    L=lcm(L0, product_{Q<q<=T, q prime} q^2, lcm(1,...,U)).

For sufficiently large X all the selected high orders divide L. For the old family this follows because its cofactors r<=R_q<=U. In (A), h<= (p-1)/2 gives r < q^a/(16a^2)<=U, so the coprime factors q^a,r both divide L. In (B) the order divides lcm(1,...,U). The elementary Chebyshev estimate theta(t)<=3t gives psi(U)<=4U eventually by summing theta(U^(1/k)); hence log L<=log L0+6T+4U <= (0.54+o(1))ell. In particular L=(log X)^(0.54+o(1)) as an upper bound, well below B.

Expose b blocks in increasing prime order, respecting the fixed residue mod L0. For q>Q no component is pinned by L0, and each p assigned to q can forbid at most one b class mod q^a, since its cofactor is already fixed. Old family charge <=5/6 if R_q=1 and <=1/4 otherwise, by generation 11. In (A) each p with exact q-adic exponent a is 1 mod 2q^a; the number of eligible primes is <=q^a/(16a^2) by counting ALL positive integers of that form up to the size bound. Total charge over a is <=(1/16) sum 1/a^2<1/8. In (B), the number N of primes of order q^a obeys N log(2q^a+1)<=q^a log 9 (all divide 9^(q^a)-1). Thus N/q^a<=log 9/(a log q). Summing from a=3 to A_q=floor(q^(1/(8 log 9))) gives <=log 9 log(A_q)/log q<=1/8, or zero if A_q<3. Overlaps can be charged twice without harm. The total charge is <=23/24 for R_q=1 and <=1/2 for R_q>=2. Every high block therefore has at least 1/24 of its residues allowed, for all previous choices. Unselected blocks are free except for the fixed low residue mod L0.

Selecting uniformly at each high block, lifting b uniformly into a consecutive interval of length B'=L floor((B-1)/L)>=B/2 starting at 2, and d uniformly in its fixed progression, gives a probability measure mu on compatible cells. Its largest cell mass is O(L0^2/(BD rho)), where rho=(1/24)^(pi(T))=exp(-O(T/log T))=exp(-o(ell)). All constants involving L0 are absolute for this fixed P. Thus >=c BD exp(-O(T/log T)) cells avoid every selected p and have the desired v3. The total log product of selected primes is O(1+T^3 log(2T)+U^2), since (A) lies below U^2, and for (B) the sum of the logs of 9^h-1 over distinct orders h<=U is O(U^2). Bounded precision therefore fits the conductor budget.

## 5. Uniform projection and actual support-count mean

For any fixed d chosen above, consider a prescribed b mod h' with h'<=z=(log X)^theta, 0<theta<0.4. Write g=gcd(h',L). CRT projection on the pinned low blocks costs at most L0 relative to uniformity, since only L0 residue information is pinned. At high blocks it costs <=24 per distinct q dividing h', using conditional probabilities as in generation 11. Thus Pr(t=b0' mod g | d)<=L0 F(h')/g, where F(h')=24^omega(h')<=C_epsilon h'^epsilon for every epsilon>0. The last inequality follows by bounding 24<=q^epsilon for all sufficiently large primes q and absorbing the finitely many exceptions. For each compatible residue t mod L the fraction of its B'/L lifts satisfying b=b0' mod h' is <=g/h'+L/B'. As h'L<=B' eventually for theta<0.4, the physical projection bound is <=2 L0 F(h')/h'. For d mod j' with j'<=z, its progression in the physical interval gives mass <=4L0/j' by the intersection-length bound. These constants are independent of n, even though the pinned pair depends on n.

At each unselected p<=z, use h'=ord_p(9), j'=ord_p(25), m=min(h',j'). The generation-4 coset estimate and the one-b-residue bound, combined exactly as in generation 11, give

    Pr_mu(p | n-s) <= C_epsilon (m^(-4(1-epsilon)/3) + p^(-3(1-epsilon)/4)).

This uses the joint projection by conditioning on d, summing the allowed residue pairs, and interpolating min(1/h',6m^(-4/3)+p^(-3/4)) against h'^epsilon; no independence assumption. For fixed gamma<3 and y=ell^gamma, choose epsilon>0 with gamma(1-2(1-epsilon)/3)<1. The grouped-order log budget and Chebyshev calculation of generation 11 then bound the expected squarefree log penalty at all unselected p<=y by O_epsilon(y^(1-2(1-epsilon)/3))=o(ell). Every selected prime has weight >=1 at arbitrary precision, including v3=2 with e3>=3. Jensen and the maximum cell mass prove U_W>=K exp(-o(ell)) uniformly on every primitive progression for W including arbitrary precision at S, squarefree precision at other inert primes <=y, 8, and e3>=3, provided log W=o(log X). The exact progression formula from generation 7 yields mean H>=c_delta(log X)^(3/2-delta) for every fixed delta>0, for sufficiently large X.

The new finite core supplies exact precision at ALL inert primes <=100000, not only previously selected prime/composite order groups. The arbitrary-cofactor and higher-prime-power families enlarge the deterministic high-order route. The conservative baseline still controls a conditional mean, NOT H(n) itself. No actual uniform lower deviation, joint central-box intersection, effective bridge, Lean acceptance, full solution, submission or prize claim follows. The root stays IN_PROGRESS.
