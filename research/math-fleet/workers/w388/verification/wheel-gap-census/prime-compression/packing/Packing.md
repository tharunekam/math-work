# Admissible quotient packing in the reverse Jacobsthal comparison

Let (Y(z)) be the maximal cutoff-prime covered interval from Erdős 687 and (h(k)) the signed, unrestricted Jacobsthal function from Erdős 970. Let (D_u(j)) be the smallest diameter of a set of (j) integers that misses a residue modulo every prime at most (u). The primary W388 clipped-diameter gate checked the exact finite duality: every (L)-site interval contains at most (m) members of such a set exactly when (L\le D_u(m+1)).

## Finite transfer

Suppose an interval ([1,H]) is covered by one class per prime in (P). Retain all rows at primes through (u). For each discarded prime (q>u), write each survivor attributed to it as (r+qj), with (0\le r<q) its original residue. All eligible (j) lie in the first (L=1+\lfloor H/(u+1)\rfloor) nonnegative indices. For each old prime (p\le u), the map (j\mapsto r+qj) permutes its residue classes. The pullback of the old forbidden class is a forbidden index residue. Thus the index set is admissible below (u); if (L\le D_u(m+1)), it contains at most (m) sites. Summing over discarded primes bounds the whole residual by (m|P\cap(u,\infty)|).

In particular, if (u\le z), (km\le\pi(z)-\pi(u)), and
\[
 1+\lfloor(Y(z)+1)/(u+1)\rfloor\le D_u(m+1),
\]
then (h(k)\le Y(z)+1). This keeps the signed initial integer and the additive one from the canonical definitions. The quotient convention uses (H) in the numerator to simplify the residue origin.

## Power bounds and their logarithmic factors

Suppose, conditionally, that (Y(z)\ll z^a(\log z)^b) for fixed (1<a<2) and (b\in\mathbb R). Take (u=\lfloor z/2\rfloor) and an integer (L_0\asymp z^{a-1}(\log z)^b) dominating the required quotient length. Eventually (L_0<u). Every old-admissible subset of such a window is then fully admissible: every remaining prime exceeds its cardinality. The classical admissible-tuple packing estimate gives cardinality (O(L_0/\log L_0)). Since (a>1) is fixed, this is (O(z^{a-1}(\log z)^{b-1})). The prime number theorem supplies (\gg z/\log z) fresh primes. Taking a sufficiently large constant multiple of
\[
 z=k^{1/(2-a)}(\log k)^{b/(2-a)}
\]
makes room for all (k) rows. Substituting in (Y(z)) yields
\[
 h(k)\ll k^{a/(2-a)}(\log k)^{2b/(2-a)}.
\]
This statement is conditional on its indicated power saving for the genuine primorial maximum. No such fixed exponent below two has been established here. The endpoint (a=1) requires a separate logarithmic-scale argument already recorded in Comparison.md.

The PNT and admissible-tuple packing corollary are written deductions. The new native Lean target tests the finite transfer against the original pinned Formal Conjectures declarations. The closure includes the earlier checked canonical residue equivalence, patching lemma, and clipped-diameter duality. For the interval sieve and admissible tuple provenance see Hensley and Richards, *Primes in intervals*, Acta Arithmetica 25 (1974), and the preceding W388 Comparison.md references. No priority claim is made.
