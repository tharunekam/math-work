# Simultaneous protection of entire shift classes with a near-square-root period cutoff

W39 generation 71, 2026-12-13 UTC. This is a written strengthening of [generation 67](../generation67-exponential-envelope/README.md), itself dependent on [generation 65](../generation65-maximum-envelope/README.md) and the earlier weighted splitting-prime, uniform singular-weight and sieve arguments. This is not a full solution of the registered A154404 conjecture, not a Lean proof, and not yet independently reviewed analytically. No external novelty beyond the recorded branch lineage is asserted.

## Statement

Write U=log log X, Z=log U, b=min(delta/4,1/16) for fixed delta>0, and fix a positive integer A0. Put D=2A0+12. In the first regime of g67 replace its family bound r<=Q^(1/3) by

    T<=c Z,    Q=exp(b exp(-K T) U),    1<=r<=sqrt(Q)/(log Q)^D,

with sufficiently large fixed K and sufficiently small fixed c as before; use eta=U^(-A0). Keep the second regime of g67 unchanged:

    1<=r<=exp(U^alpha),    T log(2 T min(U,1+log r))<=c_alpha Z^2,
    eta=exp(-min(A0 Z,c5 Z^2/T)),    0<alpha<1 fixed.

In BOTH regimes let h_1,...,h_r be any distinct shift VALUES F_s+C_t with registered s>=2 and 1<=t<=T, subject only to h_i<=X/4. They need not have large Fibonacci index or unique indexed representation. Define E_i to be the complete set of indexed pairs (s,t) in this prefix having value h_i. There exists a common odd squarefree modulus M and residue a modulo M with

    log(2M)<=min((log X)^delta,(log X)^(1/8))

such that the following hold for sufficiently large X:

* For every i separately, at least (1-O(eta)) X/(2 phi(2M) log X) integers n in [X/2,X], n=a mod M and n=h_i+1 mod 2, have their complete set of registered prefix representations exactly {(n-h_i,s,t):(s,t) in E_i}. In particular they have exactly |E_i| indexed triples and one distinct prime summand within the prefix.
* These r sets are disjoint. On either parity refinement of the common progression the fraction of targets with ANY registered prefix representation is O(eta).

Constants are uniform in the prescribed family as in g67. Neither assertion excludes representations in rows t>T.

For example, for r=4 protect h=2,3,4,5. For every T>=2 the respective exact classes are

    E_2={(2,1)}, E_3={(2,2),(3,1)},
    E_4={(3,2),(4,1)}, E_5={(4,2)}.

Thus there is a single progression containing X^(1-o(1)) targets of each parity with exactly one indexed prefix witness, and X^(1-o(1)) targets of each parity with exactly two indexed prefix witnesses using the SAME prime. Simultaneously a proportion tending to one of each parity refinement has no prefix witness at all. The prefix may grow as floor(c' Z^2/log Z), choosing a sufficiently small c'>0 and the second-regime adaptive eta. This differs from protecting individually unique large-Fibonacci-index shifts, and does not rely on the global sharp multiplicity-two theorem for its proof.

## 1. Near-square-root period filter

Retain the weighted splitting-prime supply and parameters of g65/g67: B=exp(bU), L=floor(Z/200), H=2^L T, J(q) the largest qualified odd splitting index in the prescribed dyadic bins. Then 2T<J(q)<4H and the Fibonacci pair period P(q) divides (q-1)/J(q). In the second regime Q=exp(U^beta) with beta=(1+alpha)/2. The original Chebotarev cutoff log Q>=A(2H)^16 remains in place. In both regimes log Q>=U^(1/2) eventually and H=O(U^(log(2)/200) Z^2).

Replace the g67 deletion P(q)<=q^(5/12) by the stronger deletion

    P(q)<=sqrt(q)/log q.

On a dyadic block x<q<=2x, every rejected q divides a positive Fibonacci number F_j with j<=floor(sqrt(2x)/log x), namely j=P(q) since the pair returns to (0,1). The log of the product of these F_j is O(x/(log x)^2), using log F_j=O(j). Consequently at most O(x/(log x)^3) distinct rejected primes lie in the block, by the log-divisor budget. Since J(q)<4H, their weight sum J(q)/q is O(H/(log x)^3). Sum over x=2^k Q, k>=0, by integral comparison:

    total deleted weight = O(H/(log Q)^2)=o(1).

This uses no unproved generic Fibonacci-order lower bound. It is stronger than a fixed polynomial exponent below 1/2 for large q. All weighted-supply lower bounds of g67 remain valid after this o(1) loss.

For the prime-counting endpoints X-h_i and X/2-h_i (with the appropriate integer roundings), retain the g65/g67 exceptional-conductor avoidance step: delete an odd prime factor of each relevant exceptional conductor if it divides twice the full retained prime product. There are at most 2r deletions, costing O(rH/Q)=o(1) under the new first-regime bound. The second-regime family size also satisfies r<=sqrt(Q)/(log Q)^D eventually, since alpha<beta. All endpoints are comparable to X because h_i<=X/4.

## 2. Protect entire equal-shift classes

Take Y=ceil(3 log X)+5. Every registered prefix witness for n<=X has 2<=s<=Y, since F_s grows exponentially; also each E_i is completely within this inventory. Remove from the indexed inventory I ALL pairs with shift value among {h_i}. In particular no zero difference remains: for z in I, h_i-z != 0. Preserve the multiplicities of all other indexed pairs, so the normalization remains the indexed one. Define

    w_i(z)=product_(odd prime p dividing h_i-z) (p-1)/(p-2),
    W(z)=max_i w_i(z).

Uniformly log(2+|h_i-z|)=O(Y), since h_i<=X/4, F_Y=exp(O(Y)), and C_T<=4^T. The elementary exponential-moment lemma of g67 applies row by row to u=h_i-C_t with the indices of removed classes omitted. Therefore its Jensen maximum-envelope bound remains

    (1/Y) sum_(z in I) W(z)<=C T min(U,1+log r).

The pointwise divisor-log and Mertens bound W(z)<=C U also remains valid. These are the same inherited constants, not a new independence assumption.

For a chosen residue a mod the current squarefree odd M, write

    A_M=(M/phi(M))/Y * sum_(z in I, gcd(a-z,M)=1) W(z).

Maintain gcd(a-h_i,M)=1 for every i. If A_M>=eta, the normalized mass on the union of protected residues h_i mod q is at most

    C eta^(-1) U T r log q (1/P(q)+1/Y).

Indeed on each row, the Cassini four-state bound gives at most 4(Y/P(q)+1) occurrences of each specified Fibonacci residue; use a union bound over r values, W<=CU, and M/phi(M)<=C log q from ascending prime selection. With the new period filter the last expression is at most

    C eta^(-1) U T [r (log q)^2/sqrt(q) + r log q/Y].

For sufficiently large Q the function (log q)^2/sqrt(q) is decreasing on q>=Q. Since r<=sqrt(Q)/(log Q)^D and eta>=U^(-A0), the first term is bounded by

    C U^(A0+1) T (log Q)^(2-D)
       <= C T U^(A0+1+(2-D)/2) = O(T U^(-4))=o(1).

For the second use r<=sqrt(B), log q<=bU and Y comparable to exp(U): its exponential decay dominates all fixed powers of U and T=O(Z^2). Thus protected mass is <=1/4 uniformly. This is the new family-size guard, valid without any spacing or uniqueness hypothesis on the protected values.

The residue support is at most T P(q)<=T(q-1)/J(q). Hence choose a nonprotected residue b_q with mass mu>=3J(q)/(4T(q-1)), and extend a by CRT. The exact normalized update is

    A_(Mq)/A_M = q/(q-1)*(1-mu)
               <= 1-J(q)/(4T(q-1))
               <= exp(-J(q)/(4Tq)),

using J(q)>2T. All h_i remain protected. As in g67 sufficient total weight to reduce A_M below eta is 4T log(C T min(U,1+log r)/eta)+O(T). Its parameter comparisons are unchanged, since only the period and family-size guard changed. If initially A_M<eta there is nothing to contract. The modulus bound follows exactly as before from log(2M)<=log 2+B log B.

## 3. Convert the protected values into exact indexed prefix classes

For each i refine the progression to n=h_i+1 mod 2, modulus 2M. On this refinement the residual n-h_i lies in [X/4-O(1), X], is a reduced residue modulo 2M, and has log equal to log X+O(1). The same individual-modulus PNT with exceptional terms removed gives

    (1+O(1/log X)) X/(2 phi(2M) log X)

prime translates of h_i. The prime-counting and prime-power errors are uniformly negligible by the original modulus bound and endpoint range. Every prime translate gives all pairs in E_i at once.

For competitors in the remaining indexed inventory I, the g65/g67 two-linear-form upper sieve is applicable since h_i-z is nonzero. The relative number of translates of h_i that also have a unit competitor is O(A_M)=O(eta) by the same weighted sum. For nonunit competitors a residual can only be a prime if equal to a prime divisor of 2M; at most TY omega(2M) exceptions, negligible. The other protected VALUES h_j are distinct from h_i. Use the pair sieve once per distinct value, not once per representation; its singular weight is at most C U. Their total relative contribution is O(r U log B/log X)=o(U^(-A0)) even under r<=sqrt(B), because b<=1/16. Thus almost all prime translates of h_i have no other prefix shift value, so their full indexed prefix class is exactly E_i.

For the prefix-free claim the inherited Brun--Titchmarsh union bound applies to I, using W>=1, and the r protected values contribute O(r log B/log X)=o(U^(-A0)). Nonunit exceptions again negligible. Hence the O(eta) fraction holds on both refinements. Disjointness is immediate from distinct shift values and the exact prefix-class condition.

The concrete four-class corollary follows by direct enumeration F_2=1,F_3=2,F_4=3,F_5=5, C_1=1,C_2=2,C_3=5 and monotonicity of both registered sequences thereafter. h=2 and 4 give odd targets; h=3 and 5 give even targets. The count bound X/(2 phi(2M)log X)=X^(1-o(1)) is uniform since log(2M)=o(log X).

## 4. Verification scope

This deduction inherits the analytical inputs of g65/g67: the weighted Kummer/Chebotarev supply, the uniform exponential singular-weight estimate, exceptional-conductor removal, and the individual-modulus PNT and upper sieve. See their references, especially Lagarias--Odlyzko, Drappeau--Fiorilli, and Montgomery--Vaughan. The near-square-root filter is an elementary additional divisor-budget estimate; the class protection and extended height follow by removing equal values, not by assuming a prime-pair lower bound. No claim of independent validation of those inherited analytic inputs is made.

Run python3 collision_regression.py for exact finite tests of the full collision-class removal, split Fibonacci period support, CRT protection, and normalized contraction. It uses weights truncated at 97 (not the analytic weights) and finite period choices with J=(q-1)/P(q), not a test of the weighted Chebotarev supply. It checks 50 performed contractions and skips three steps whose finite protected-mass guard fails. It is a structural regression only, not a proof of the asymptotic or a Lean verification. The full registered conjecture remains unresolved.
