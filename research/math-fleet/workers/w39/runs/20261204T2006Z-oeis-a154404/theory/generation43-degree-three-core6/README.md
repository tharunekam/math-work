# Core 6 with intersection degree three

W39 generation 43, following the generation42 primitive-capacity and generation43 core-12 packets. This is a progression-admissibility theorem only, not the registered pointwise conjecture. The two-odd-prime Catalan support construction and its independent review are retained from ../catalan-support/TWO-ODD-COORDINATES.md and TWO-ODD-REVIEW.md.

## Proposition

Let M be a positive even modulus and R any residue. For every odd p|M with R nonzero modulo p, suppose its exact Fibonacci matrix period P_p divides 6q and q divides P_p for some squarefree q whose prime factors are at least 5. Group these coordinates by q, with support the set of its prime factors. Suppose the intersection graph of distinct nonempty supports has maximum degree THREE. Then infinitely many positive integers congruent to R modulo M have a registered odd-prime + positive Fibonacci + Catalan representation. There is no bound on the number of groups, the support cardinalities, or the prime powers dividing M. Periods at zero-residue coordinates are unrestricted.

## 1. One-hit capacities

Use s=m*u, where m=6 for odd R and m=2 for even R, and u is a unit with fixed reduction modulo 6. The generation43 one-hit lemma applies because v_2(P_p)=1. There are no nonsplit primes of such period: the nonsplit eigenvalue alpha obeys alpha^(p+1)=-1, implying A^(p+1)=-I, hence p+1 = P_p/2 mod P_p. The right side is odd, while p+1 is even. The exceptional p=5 has period 20, which does not divide 6q. Thus all eligible primes satisfy p=1 mod 2q. The core q=1 has no odd prime coordinates because G(6)=L_3=4.

For q>1 write V=phi(q). The generation42 primitive quotient J=product_(e|q) L_(3e)^mu(q/e) satisfies 0<J<2*alpha^(3V), alpha=(1+sqrt(5))/2. Every eligible p divides J by exact-period minimality. Uniform independent units modulo the support primes yield V distinct tuples, each coordinate hits at most one tuple, so a group with h eligible distinct primes has hit probability <=h/V.

For q>=3000, V>=q^(6/7)>900, since (l-1)^7>=l^6 for l>=5. The h distinct prime factors have product >(2q)^h h!>(2qh/3)^h. If h>=4V/27, this is at least B^(4V/27), where B=floor(8*3000*900/81)=266666. The exact inequality

    B^4 * 1000^81 * 900^54 > 1619^81 * 901^54

implies B^(4V/27)>alpha^(3V)*(1+1/900)^(2V)>=4*alpha^(3V), contradicting the upper bound for J. Here alpha<1619/1000 and (1+1/900)^900>=2. Thus h/V<4/27 for q>=3000.

For all 910 squarefree q<3000 with prime factors >=5, the two arithmetic programs independently compute J using Lucas fast doubling and subsets versus linear recurrence and integer support census. They remove every eligible prime <=2^20 with full valuation. The remaining factor N need not be fully factored: the number of distinct remaining eligible primes is <=floor((bit_length(N)-1)/20). The only nonsingleton support with h/V>4/27 is q=35, h=4, V=24 (probability <=1/6). The only singletons exceeding h/V=1/4 are 5 and 7, both with h=2. Their bad events are defined as at least two hits, with probabilities <=1/4 and <=1/6, respectively. All other singleton bad events are any hit and have probability <=1/4. For every nonsingleton the bad event is any hit. Complete row digest: 03bde8f522ded19d7c67eeffd0aae66eb31e24916cb6d08e174c20978cfe84be.

## 2. Condition on singleton avoidance

All singleton events use distinct independent variables. Condition on all singleton absences, which has positive probability. The remaining distribution is still a product distribution: each affected support-prime variable is uniform on its allowed subset (of original mass >=3/4), with all others unchanged.

For a nonsingleton group i let c_i be the number of its singleton neighbors, and d_i its degree in the remaining nonsingleton intersection graph (including q=35 if present). Then c_i+d_i<=3. Its conditional bad probability p_i' is <=p_i*(4/3)^c_i by bounding the numerator by its original probability and dividing by the joint mass of the affected variable restrictions. Restrictions on other variables are independent and cancel. The remaining graph still gives joint independence from all nonneighbors.

For every regular nonsingleton, p_i<=4/27. If d_i>=1 then

    p_i' <= (4/27)*(4/3)^c_i
         <= (4/27)*(3/2)^(3-d_i)
          = (1/3)*(2/3)^(d_i-1).

If d_i=0 then p_i'<=256/729<1. Isolated regular vertices can be avoided independently. Notice that the degree count includes the exceptional vertex, even when not conditioned on it.

## 3. Degree-aware conditional avoidance, including the exception

Set x=1/3. First consider only regular vertices and prove simultaneously by induction on |S| that the joint absence of any subset S of regular vertices has positive probability, and for a regular vertex i outside S with d_i>=1, the conditional bad probability is <=x if S omits at least one of its d_i neighbors, and <=x/(1-x)=1/2 otherwise. Isolated vertices have their unconditional probability <1. The base case follows from the probability bounds. For positivity at size k, remove one element from S and apply the induction hypothesis (every conditional bound is <1). For the conditional estimate, partition S into neighbors U of i and nonneighbors T. Joint independence gives P(A_i | absence(T))=p_i'. If U is empty this already gives the bound. Otherwise,

    P(A_i | absence(S)) <= p_i' / P(absence(U) | absence(T)).

Factor the denominator by adding members j of U one by one. Each conditioning set has size <k and omits i, a neighbor of j. Thus each factor is >=1-x, so the conditional probability is <=p_i'/(1-x)^|U|. If |U|<=d_i-1 this is <=x; if |U|=d_i it is <=1/2. This proves the simultaneous claim and the positive joint absence of all regular vertices.

If the exceptional q=35 group exists, condition on all regular absences last. Its conditional probability is bounded using the same decomposition, each regular neighbor estimate <=x because the exception is omitted from the conditioning set. Consequently

    P(A_35 | all regular absences)
    <= (1/6)*(4/3)^c_35*(3/2)^d_35
    <= (9/16)*(8/9)^c_35 < 1.

This includes an isolated exception. All nonsingleton events can therefore be avoided with positive conditional probability, and all singleton events were already avoided. The resulting tuple has at most two total hits, from the charged 5 and 7 groups.

## 4. Transfer and scope

Extend the unit to the full period lcm for all odd primes dividing M by surjectivity of unit-group reduction. At a zero-residue prime the Fibonacci zero rank divides its pair period and cannot divide m*u unless it divides m; this cannot happen for an odd prime because F_2=1 and F_6=8. Choose a positive index s=m*u. Its Fibonacci parity is opposite R. The earlier Catalan support theorem supplies a fixed positive even Catalan nonzero at exactly the (at most two) zero odd-prime coordinates of R-F_s and divisible by all other odd primes dividing M. The resulting reduced odd residue class modulo M contains infinitely many odd primes by Dirichlet, yielding the claimed progression members.

The finite certificates validate the arithmetic inequalities and capacities, not the entire symbolic proof. No independent analytical review or Lean check of this packet yet. A preliminary script with a shadowed loop variable failed its integrality assertion; it was corrected before the two completed replays. This expands the degree-two theorem of generation42, but does not settle unrestricted degrees, repeated support powers or pointwise positivity. No full proof, counterexample, or upstream submission.
