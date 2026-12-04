# Finite certificate strategy for w20 force383

These are mathematical derivations and an implementation plan, not a Lean checker receipt.

## Sharpened forest potential
Write u(r)=(r+1)/r. Choose g(r)>=2r-1 such that every prime successor i with r|(i+1) satisfies i>=g(r). A default g(r)=2r-1 always works. For finitely many explicit r, larger g(r)=k*r-1 can be justified by giving composite witnesses for all smaller even multipliers2,4,...,k-2. Odd multipliers produce even i>2.

Set W(r)=(g(r)+1)/(g(r)-1). Then1<=W(r)<=r/(r-1). For an edge r|(i+1),

    u(i) W(i) <= (i+1)/(i-1) <= (g(r)+1)/(g(r)-1) = W(r).

The exact injection-and-product cancellation proof of the existing leaf_product lemma now applies with terminal charge u(r)W(r). It needs no Dirichlet theorem or assertion that g(r) itself is prime. A finite certified table of g overrides, with default2r-1, suffices globally.

For a fixed odd divisor d and a lower bound N, choose the earliest dyadic candidate r0=2^a*d-1>=N not ruled out by composite witnesses. If r0 is prime, it has charge u(r0)W(r0). Every later dyadic candidate r is at least2r0+1, so

    u(r)W(r) <= (r+1)/(r-1) <= (r0+1)/r0 <= u(r0)W(r0).

Thus this one charge bounds all roots with odd part d, even if r0 is not actually prime. No primality certificate for r0 is required.

## Reserved huge seed
The separately established seed q is a support prime with q>=2^200, q|(2^p+1), and3|q+1. The factor3 from2^p+1 plus the factor3 fromq+1 leave the small odd budget3^4*31*47*127 after removing127. Write2^p+1=q*D andq+1=3*E. Cancelling q and3 when removing q from the support transforms the balance to D*E*product_U(r+1)=2^k*(C/3)*product_U r. Sinceq!=3, still3|D. The generalized terminal_budget therefore spends only C/9, namely the stated small budget. There is no exceptional q-token. The only product correction is(q+1)/q, which is at most the deliberately looser bound(2^200+1)/(2^200-1) used by the scripts. Any other factors consumed byq+1 can be ignored for an upper bound.

After additionally selecting a small support prime r with odd part d ofr+1, update B toB/d*r and accumulated product A toA*(r+1)/r. If281 has been removed, B starts at3^3*31*127*281 and the exact target ratio is268830171/2^28. Otherwise B starts at3^4*31*47*127, N=414, and the target ratio is134893431/2^27.

## Root-budget dynamic program
For each odd d>1 dividing B, assign the terminal charge upper bound just described. The product of these odd parts over distinct non-pure terminal roots divides B. A dynamic program indexed by divisors of B bounds the maximal product of charges, allowing repeated choices only when the prime multiplicities in B permit them. Allowing repeated identical roots is conservative. Its correctness is a simple induction on the number of terminal roots, using the divisibility budget.

Pure2 terminal roots are Mersenne numbers. Use a finite list through exponent60 with composite witnesses for the omitted values. Bound all exponents a>=61 by

    product 2^a/(2^a-2) <= 1/(1-sum_{a>=61}2^(1-a))
                              = 2^59/(2^59-1).

The scripts currently use the slightly sharper odd-exponent tail, but the all-exponent tail differs by less than10^-18; the minimum recorded no383 prune margin exceeds2.5*10^-13. The all-exponent bound removes any need to prove exponent primality or parity.

## Coarse next-prime bound
If every remaining support prime is at least N, and B has M prime factors counted with multiplicity, there are at most M non-pure terminal roots. Their product of old charges is at most((N+1)/(N-1))^M. All pure2 root charges together are at most(N+1)/(N-3). Applying the elementary product inequality product(1-x_i)>=1-sum x_i gives the combined bound

    (N+1)/(N-(2M+3))

provided N>2M+3. If the needed ratio after reserving the huge seed is1+delta, a least remaining prime must therefore be at most

    (2M+4)/delta +2M+3.

All explored branch bounds are below2^46, so the huge seed is never accidentally selected.

## Kernel-checkable tree structure
At a branch node, the hypotheses supply primality of the actual least remaining r. Its successor odd part divides B since all remaining support primes are at least r and any odd divisor ofr+1 is smaller thanr. Enumerate r=2^a*d-1 for d|B within the coarse upper bound. Every enumerated value either has a composite witness, violates the exact abundance upper bound, or points to a child state. At a leaf, validate the exact rational DP cap against the required ratio including both seed correction and2^p/(2^p+1) lower bound.

The verifier needs composite certificates only. It never needs to prove that an exploratory candidate is prime: a composite left in the candidate list adds an unnecessary branch and does not remove a valid case. A proper divisor witness2<=d<n withn%d=0 suffices; all selected support candidates in the complete no383 run are below2^46. Cap table searches can be conservatively truncated above2^50 so their omitted composite tests stay similarly bounded.

A generic Lean tree-validator soundness theorem can separate finite arithmetic from the finite-set and forest arguments. For rational DP tables, check that each supplied state value bounds charge(d)*value(B/d) for every nontrivial divisor d; induction then gives the required universal cap. A full recomputation of the DP is also possible.

## Completed arithmetic runs
The no281/no383 exact-rational run (`no383_exact.py`) closed4384 nodes at depth at most22, with3108 terminal-cap prunes and28 nodes with no candidates. No unresolved leaves occurred. Largest candidate upper bound was49262865401929; largest selected support candidate was35184094183423. Minimum exact prune gap was approximately2.5576651026854503e-13. The file records exact fractions. These results remain computational evidence until the general reductions and composite certificates are checked in Lean.
