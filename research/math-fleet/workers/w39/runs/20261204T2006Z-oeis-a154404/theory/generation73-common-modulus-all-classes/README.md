# One modulus for all protected shift classes, with disjoint residue allocations

W39 generation 73, 2026-12-13. This is a written deduction from the g65 weighted splitting-prime supply, g67 singular-weight estimates and g71 collision-class treatment. It is not independent verification of those inherited analytical inputs, not Lean-checked, and not a full solution of OEIS A154404. The distinct change is to use one common full prime product for every single protected class, allowing different residues, rather than require all protected shifts to survive in the same residue.

## Statement

Let U=log log X, Z=log U, b=min(delta/4,1/16) for fixed delta>0, and fix A0>0. For sufficiently small positive constants c,c5, assume

    T log(2T)<=c Z^2,    eta=exp(-min(A0 Z,c5 Z^2/T)),    T>=1.

For sufficiently large X, let H_X be the set of ALL distinct shift values h=F_s+C_t<=X/4 with s>=2 and 1<=t<=T. Let E_h be the full indexed class of such pairs having value h. There exist odd squarefree, coprime integers M0,R depending on X,T, not h, with M=M0 R and log(2M)<=min((log X)^delta,(log X)^(1/8)), and a residue a_h mod M0 for each h, such that:

1. For every h and EVERY tail residue d mod R with gcd(d-h,R)=1, the combined residue a_(h,d) mod M obtained by CRT has the following property. On its refinement n=h+1 mod 2, at least

       (1-O(eta)) X/(2 phi(2M) log X)

   targets in [X/2,X] have their full registered prefix representation class exactly {(n-h,s,t):(s,t) in E_h}. On EITHER parity refinement the fraction with any registered prefix witness is O(eta).
2. Write r=|H_X|. One may give each h at least floor(phi(R)/r) such tail residues, all disjoint across the classes. Thus the associated progressions can be selected pairwise distinct modulo the SAME M. No bound on r like sqrt(Q)/polylog(Q) is required. For this statement the entire set H_X is used, with r=O(T log X).
3. Counting all allowed tail residues for a fixed h gives at least (1-O(eta)) X/(2 phi(2M0) log X) exact-class targets. These sets are pairwise disjoint for distinct h regardless of whether their progressions overlap. In particular there are at least c' XT/phi(2M0) targets of EACH parity with exactly one indexed prefix witness, for an absolute c'>0 (large enough X). This is a count of targets with only one representation in the specified prefix, NOT exactly one in the unrestricted problem.

Here eta tends to zero. The second-regime moving-prefix scale T<=c' Z^2/log Z is available for the whole inventory when each shift may choose its own residue. This is not a strengthening of g71's requirement of a SINGLE common residue for all shifts: it is a different, simultaneous common-modulus conclusion.

## 1. One global exceptional-conductor exclusion

Use the g65 weighted supply with Q=exp(sqrt(U)), B=exp(b U), B0=B/2, L=floor(Z/200), H=2^L T. Its field-degree/discriminant cutoff log Q>=A(2H)^16 holds eventually since T=O(Z^2) and 16 log(2)/200<1/2. In [Q,B0] the weighted sum J(q)/q is >=c0 Z^2 for an absolute c0>0, using the log-log span (1/2)Z+O(1). Delete the g71 small-period primes P(q)<=sqrt(q)/log q, losing O(H/(log Q)^2)=o(1). These estimates are inherited from the cited branch notes, not a new independent proof of Chebotarev.

Reserve k+1 distinct ordinary primes in (B0,B], with k=ceil(2/b); they exist for large X by the ordinary PNT. There is no requirement that these tail primes split in any Kummer field.

We need not delete one conductor factor per shifted endpoint. Rechecked Drappeau--Fiorilli, Theorem 1.2 and eq. (1.4), https://doi.org/10.1112/tlm3.12030 (HTML at https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/tlm3.12030 ). In its notation an x-exceptional primitive real character has conductor <=exp(sqrt(log x)) and zero beta>1-b_Page/(2 sqrt(log x)). Consider the unique possible X-exceptional character instead. For every x in [X/4-1,X], if an x-exceptional character is not X-exceptional its conductor is within the X cutoff, and hence beta<=1-b_Page/(2 sqrt(log X)). Its contribution x^beta/(beta phi(m)) is bounded by O(X exp(-c sqrt(log X))) uniformly (beta is near 1). Thus the ordinary exponential-error PNT at all such endpoints holds for moduli excluding the single possible X-exceptional conductor. No simultaneous endpoint-independence assumption, no GRH, and no claim that a Siegel zero does not exist.

Form the product of all core candidates and all k+1 reserved primes. If the exceptional conductor divides twice that product, remove one odd prime factor of the conductor from the candidate set. A primitive nonprincipal real exceptional character cannot have conductor 1 or 2. If its conductor does not divide the product, no removal is needed. The weighted loss from a core removal is <=4H/Q=o(1); if the removal is a tail prime, k remain. The modulus M0 is the product of ALL remaining qualifying core primes (not the primes until a stopping time), and R is the product of k retained reserved primes. The resulting modulus and every divisor of twice it avoid the exceptional conductor. The modulus bound follows from log(2M)<=log 2+B log B as in g65; in particular all prime-counting endpoint moduli lie in the required exponential-error range. The sharper global deletion works for a family of any size.

## 2. Keep the same core prime product after a threshold crossing

Take Y=ceil(3 log X)+5 and the prefix inventory of all indexed pairs 2<=s<=Y, 1<=t<=T. Every actual witness of a target <=X is here, and E_h is complete. Fix h and remove its entire equal-value class. For a remaining indexed value z use w_h(z)=product over odd p|h-z of (p-1)/(p-2). The g67 uniform first moment gives sum w_h(z)/Y<=C T, and the pointwise bound is O(U); both apply because log(2+|h-z|)=O(Y). There is no maximum over a family, only the one individual weight.

For a residue a mod the current squarefree m, maintain gcd(a-h,m)=1 and put

    A=(m/phi(m))/Y * sum_{z surviving gcd(a-z,m)=1} w_h(z).

Process EVERY retained core prime q in increasing order. When A>=eta, the normalized protected mass is at most

    C eta^(-1) U T log q (1/P(q)+1/Y).

This is o(1) uniformly: eta>=U^(-A0), log q<=bU, P(q)>sqrt(q)/log q, q>=Q=exp(sqrt U), and Y is comparable to exp(U). Hence it is <=1/4. The g71 Cassini/support argument (with only one protected value) gives a nonprotected residue carrying at least 3J(q)/(4T(q-1)) of the normalized weight. Choose it and extend by CRT. Then

    A_new/A <= 1-J(q)/(4T(q-1)) <= exp(-J(q)/(4Tq)).

If A<eta, choose ANY residue different from h mod q. The unnormalized surviving weight cannot increase, so A_new<=A q/(q-1)<eta Q/(Q-1). After the first threshold crossing the invariant A<=eta Q/(Q-1) holds for every subsequent step: if A>=eta, contraction restores nonincrease, while if A<eta the preceding bound applies. This is the key to taking all core primes and still keeping one common modulus. There is no cumulative normalization loss after a crossing.

The threshold must be crossed by the end, since otherwise the product of contractions over the full core would give A_final<=CT exp(-sum_q J(q)/(4Tq))<eta. Indeed the required weight is 4T log(CT/eta)<=O(T log(2T))+4 min(A0 TZ,c5 Z^2), less than c0 Z^2 for suitable small c,c5, and the removed weight is o(1). The argument is uniform over h, including coincident indexed shifts. Thus for every h there exists its own residue a_h mod the SAME M0 with A<=eta Q/(Q-1).

## 3. Reserve independent CRT digits

For every h, exactly phi(R) residues d mod R avoid h at every reserved prime. Extend a_h by any of these. The new normalized mass is at most A R/phi(R)=(1+o(1))eta, since k is fixed and each reserved prime exceeds B/2. The protected residual stays a unit. Moreover phi(R)>=(B/2-1)^k, which exceeds r=O(T exp(U)) for large X because kb>=2 and T=O(Z^2). To allocate distinct progressions, order the r classes arbitrarily and take floor(phi(R)/r) previously unused allowed tail residues per class. At each step at most (r-1)floor(phi(R)/r) residues have been used, so at least floor(phi(R)/r) allowed ones remain. Distinct tail residues force distinct full CRT residues even when core residues coincide. This combinatorial allocation needs no uniform distribution of Fibonacci or Catalan residues in R.

## 4. Exact-class counts and total singleton targets

For a fixed h and any core or tail extension, refine by n=h+1 mod 2 to obtain the odd protected residual in a reduced class modulo 2m. Its two counting endpoints are comparable to X and lie in [X/4-1,X]. The global exclusion in section 1 and the individual-modulus PNT give (1+O(1/log X)) X/(2 phi(2m) log X) protected prime translates. Every one of them supplies all of E_h.

The g65/g71 two-linear-form upper sieve bounds the competitors of different shift value by relative O(A), after parity refinement costing at most a factor two in the normalized weight. In detail for a unit competitor z the bound is C N/(log N)^2 (2m/phi(2m))^2 w_h(z)+O(N^(1/16)), N=X/(4m)+O(1), and division by the protected count and summation gives O((m/phi(m)) sum_surv w_h(z)/log X)=O(A). The summed errors are negligible, as T=O(Z^2), Y=O(log X), and log(2m)<=(log X)^(1/8). A nonunit residual can be prime only if equal to one divisor prime of 2m; at most TY omega(2m) such exceptions are negligible. The prefix-represented fraction on either parity refinement is O(A) by the same Brun--Titchmarsh union bound used in g65, plus O((m/phi(m))/log X) for the single protected shift. Thus all but O(eta) of protected prime translates have precisely the indicated indexed class, while only O(eta) of either parity refinement has any prefix witness.

For a fixed h, all phi(R) allowed tail classes are disjoint and cover the core progression's reduced tail classes. Their exact-class counts sum to the asserted lower bound with phi(2M0) instead of phi(2M). For distinct h the resulting exact-class target sets are disjoint by definition (the competing inventory includes all other classes). This summation does not rely on the allocation of pairwise distinct tail residues in section 3.

There are >=c'' T log X distinct singleton shift classes of each parity in H_X. Indeed take 4T+4<=s<=floor(log X/(2 log 2)), 1<=t<=T. The adjacent Fibonacci gaps on both sides of s exceed C_T<=4^T (from F_j>=2^floor((j-2)/2)), so each shift is unique even against all earlier and later indices. Also F_s<=2^s<=sqrt X and C_T=X^o(1), giving h<=X/4. The three-period Fibonacci parity pattern gives a fixed positive fraction of each parity for every Catalan t. Multiplying the number of these classes by the per-class lower bound proves the stated total singleton count for each target parity. This argument does not need the global multiplicity-two theorem, and does not eliminate witnesses beyond t=T.

## 5. Scope and regression

The novel steps are global endpoint conductor exclusion, stable threshold maintenance over an entire common core, and unrestricted simultaneous allocation of tail digits. The weighted splitting and two-form sieve inputs remain inherited analytical dependencies. The finite regression uses the indicated nine actual split-period primes, small T=1..4, Y=128, weights truncated at 19, and three artificial small reserved primes. It checks complete indexed class removal, exact integer normalized contraction and threshold invariants, complete gcd refiltering, and injective assignment of three tail residues per protected class. The finite thresholds need not all be attained; the test counts precisely which are attained, not an empirical assertion of asymptotic prime supply. It does not test exceptional zeros, prime distribution, or the complete conjecture. Run node verify.mjs to reproduce the structural checks. No upstream filing is warranted.
