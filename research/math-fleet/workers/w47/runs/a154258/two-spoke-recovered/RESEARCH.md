# W47 — determinant-budget escape on period interaction graphs

Target: Sun OEIS A154258, `∀ n ≥ 5, ∃ p s t, p is an odd prime, s,t ≥ 2, p+F_s+F_t²=n, and at least one of F_s,F_t is odd`.

Scope: new mathematical obstruction to a finite prime congruence cover of the full admissible index grid, **not a root proof or disproof**. In particular, a pair escaping a finite prime list need not yield a prime residual (or even a positive residual for a prescribed n). The statement here only concerns avoiding finitely many congruences, with arbitrary fixed residues. No assertion of a pointwise primality bound is made. The remote branch and registry could not be read in this run (authenticated GitHub 403 API rate limit at 18:19:30 UTC on 2026-12-05; public raw and browser also inaccessible). This is a detached research checkpoint, not a remote commit; compare against live state and ownership before integrating. No upstream submission was attempted.

## 1. Setup and injective fibers

Let Q=[[1,1],[1,0]], F_0=0,F_1=1, and T_p be the exact order of Q in GL_2(F_p), i.e. the state period of Fibonacci modulo p. Let B be a positive multiple of 6, and let V be a finite collection of distinct odd primes q≥7 not dividing B. Consider a finite set P of odd covering primes p whose periods have the form

    T_p | B D_p,
    D_p = product_{q in V} q^{v_q(T_p)},
    all remaining factors of T_p divide B.

Fix arbitrary residue targets c_p modulo p (for an arithmetic-progression cover these are residues of the common input). Suppose a base index pair (s0,t0) modulo B escapes every p with D_p=1, satisfies the desired shift parity, at least one Fibonacci term odd, and 2^{v_2(B)} divides s0. Fix t≥2 in the class t0; the parity and base escapes are unchanged. Choose s≥2 by CRT from s≡s0 (mod B) and independent uniform residues modulo q^A for q∈V, where A bounds all v_q(T_p). All s so obtained have the same Fibonacci parity as s0. Any positive representative may be taken.

For p with D_p>1, p≠5: T_5=20 (direct Q^k check), and the primes 2,5 cannot belong to V. In a splitting field of the characteristic polynomial x²−x−1 modulo p, its two distinct eigenvalues are λ and μ=−λ^{-1}. The odd parts of their orders agree; their lcm is T_p. If the polynomial splits, their orders divide p−1. Otherwise Frobenius interchanges them and λ^{p+1}=−1, so the odd part of T_p divides p+1. Thus

    p≡±1 (mod D_p),   p≥2D_p−1.

The latter follows since p is odd and D_p is odd. In particular p is not one of the prime factors of D_p.

Because s is a multiple of the 2-primary part of T_p, λ^s has odd order and s is even. Hence

    F_s = (λ^s − λ^{-s})/(λ−μ).

On varying the CRT coordinates belonging to D_p, with s mod B held fixed, the D_p different residues give D_p distinct λ^s: equality would imply that ord(λ), hence D_p, divides the difference of the indices, contrary to distinctness. For x,y in the odd-order subgroup, x−x^{-1}=y−y^{-1} implies (x−y)(1+1/(xy))=0. The alternative xy=−1 is impossible in an odd-order group in odd characteristic. Therefore F_s is injective on those D_p coordinates. The event p | c_p−F_s−F_t² has probability at most 1/D_p, conditional on the fixed base class and t. It depends only on the coordinates in the support of D_p. This holds for **every** choice of c_p.

## 2. Integer determinant budget

For each fixed D>1, let k_D be the number of covering primes p with D_p=D. Since Q^{BD}≡I mod p for every such p, p² divides det(Q^{BD}−I), and the product of their squares divides it. For even BD, |det(Q^{BD}−I)|=L_{BD}−2=φ^{BD}+φ^{-BD}−2<φ^{BD}, where φ=(1+√5)/2<13/8. Thus

    k_D / D < B log(φ) / (2 log(2D−1))                     (1)

when k_D>0 (the strict upper bound also holds for zero). An optional stronger exact bound uses distinctness: the j-th smallest possible p is at least the j-th element of 2D−1,2D+1,4D−1,4D+1,..., and hence ≥j(D−1). So

    ((D−1)^k_D k_D!)² ≤ L_{BD}−2 < (13/8)^{BD}.          (2)

For any α>0 and D≥D0, k_D≥αD is impossible if

    (((D0−1) α D0)/3)^{2α} ≥ (13/8)^B,                    (3)

provided the left base is at least 1. Indeed k!≥(k/e)^k≥(k/3)^k follows by integrating log on [1,k] (also true for k=1). In (2) substitute this bound, then k_D≥αD and monotonicity of the base. All particular inequalities below are certified by comparing integer powers; no numerical estimates of logarithms are used by the certificate script.

## 3. Two-spoke matching theorem (unbounded primes, both parities)

Take B=6. There are no odd base covering primes, because L_6−2=16 and each such p would satisfy p²|16. For n odd choose s0=2,t0=2 modulo 6, and for n even choose s0=2,t0=3 modulo 6. These have respectively even and odd F_s+F_t² and at least one odd term. They meet the 2-primary restriction on s.

**Theorem A.** No finite odd-prime congruence cover of either admissible parity grid can use only periods dividing 6, 6q, or 6qr, where q,r≥7 are distinct primes, and the graph of allowed two-spoke supports {q,r} has maximum degree 1. The number of such spokes/edges and their sizes are unrestricted. Singleton periods 6q may occur at either endpoint.

Proof. For q=7,11,13, exact products of the first 4,5,6 candidates respectively in (2) exceed L_{6q}−2. Hence k_q/q≤3/7 for all three. For q≥17 the same bound follows from (1), since (13/8)^6≤33^(6/7). At each vertex remove all singleton bad residues. The remaining good residue set has relative size at least 4/7. For any edge qr, D=qr≥77 and (1) yields k_D/D<16/49, using (13/8)^6≤153^(32/49). Thus its union of edge bad events cannot cover the product of the two good residue sets, which has relative size ≥16/49. Each edge therefore has a good assignment at both endpoints. Edges are disjoint, and isolated vertices also have nonempty good sets. Combining these assignments by CRT supplies a global admissible pair escaping all p. This contradicts a full cover. QED.

## 4. Nested star theorem through fourth powers

**Theorem B.** For B=6, no finite odd-prime congruence cover of either admissible parity grid can use only periods dividing 6 or 6q^a, with q≥7 prime and 1≤a≤4. The number and sizes of q are unrestricted.

Proof. At each vertex q select s mod q^4. By the injective fiber bound, the bad event from the group with D=q^a has probability at most k_{q^a}/q^a. For a=1 this is ≤3/7 by Theorem A. For a=2,3,4 apply (3), respectively with

    D0 = 49, 343, 2401;
    α  = 11/40, 17/100, 3/25.

The exact inequality certificates pass for all three. The total bad proportion at any vertex is strictly less than

    3/7 + 11/40 + 17/100 + 3/25 = 1391/1400 < 1.

There is a good assignment at every vertex; their CRT combination escapes all primes. QED.

Combining A and B permits arbitrary isolated vertices with exponents up to four alongside disjoint two-spoke edges, provided the exponents at vertices incident to those edges are one. This is a restriction on full covers, not just a bounded sample of index pairs.

## 5. General interacting two-spoke graph, bounded degree and powers

This is a separate sufficient criterion, allowing overlapping edges. Suppose the support of every D_p has at most two vertices, with maximum exponent A. Define Δ as the maximum degree of the graph of two-vertex supports, and suppose all q≥2^m (as well as q≥7 and q∤B). Let

    H_A = Σ_{a=1}^A 1/a,
    J_A = Σ_{a,b=1}^A 1/(a+b),
    u = 3 B H_A / (8 m),
    v = 3 B J_A / (8 m).

By (1), log(2D−1)>log D, log φ<1/2, and log 2>2/3, singleton bad events grouped over all powers at a vertex have probability ≤u, and two-vertex bad events grouped over all powers of the two variables have probability ≤v. The two logarithm bounds follow respectively from exp(1/2)>1+1/2+1/8+1/48>13/8 and log 2=2 Σ_{j≥0} (1/3)^{2j+1}/(2j+1)>2/3. Assume u<1. Restrict each vertex independently to its nonempty singleton-good set. The probability of any grouped edge bad event is now ≤v/(1−u)^2, because the conditioning event on its two endpoints had probability ≥(1−u)^2. Edges with disjoint supports remain mutually independent of each other in the strong sense required by the local lemma: each event is independent of the sigma-algebra of all non-neighboring events. An edge has at most d=2Δ−2 neighboring edge events.

**Theorem C.** Under the base escape hypothesis of section 1, no full cover exists if u<1 and either Δ=0, Δ=1 with v<(1−u)^2, or Δ≥2 with

    v < (1−u)^2 x (1−x)^{2Δ−2},    x=1/(2Δ−1).

Proof for Δ≥2 (finite symmetric local lemma). For events E_i and any subset S excluding i, induct on |S| to prove P(E_i | no E_j,j∈S)≤x and positivity of the conditioning event. Split S into neighbors N and non-neighbors R. P(E_i | avoid R)=P(E_i) by independence. The probability of avoiding N conditional on avoiding R is at least (1−x)^|N| by sequential conditioning and the induction hypothesis (when N is empty independence suffices). So P(E_i | avoid S)≤P(E_i)/(1−x)^d≤x. Positivity of all avoidance intersections follows by sequential conditioning. In particular, there is a CRT assignment avoiding all events. For Δ=0 no edges remain; for Δ=1 edges are disjoint and each has positive probability of avoidance. QED.

Example, B=6, A=1, Δ≤2: take m=12 (q≥4096), u=3/16, v=3/32, x=1/3. The inequality v < (1−u)^2·4/27 holds exactly. This covers arbitrarily large paths and cycles, not just disjoint star groups. Larger exponents/degrees admit explicit thresholds; `audit.py` prints the first integer m passing this particular sufficient test for 60 parameter triples. For B>6 the base escape hypothesis must be checked separately; the table is not an unconditional exclusion for those B.

## 6. Verification and remaining gaps

`audit.py` uses integer and rational arithmetic to certify every numerical inequality in A/B and the table for C. `orbit_audit.py` independently computes Fibonacci periods by direct recurrence for every odd prime ≤10,000; for eligible supports it checks the entire restricted orbit for injectivity, verifies p≡±1 mod D and independently tests the determinant divisibility modulo p² by fast doubling. These computations are regression checks, not the proof of the unrestricted assertions. `BudgetCertificates.lean` is an **unrun** Mathlib numerical certificate candidate, not a formalization of the algebraic or local-lemma argument. The pinned Lean toolchain was unavailable in this container; no kernel receipt is claimed.

The full Sun root remains open. The present method cannot exclude arbitrary interacting periods with high support size or unbounded exponents at a single vertex; the determinant budgets alone do not establish primality of any positive residual. No counterexample is constructed. The prior 26 finite parameter rows cannot be safely recovered from the inaccessible remote branch, so they were not purportedly checked. This checkpoint is intentionally outside shared source paths until the live branch and controlling claim can be read and concurrent owners confirmed.

## 7. Strengthened nested star theorem through ninth powers

Theorem B extends to **1≤a≤9** for all q≥7. For odd D, put M=Q^(3D). Its determinant is −1 and its trace is L_(3D); Cayley–Hamilton gives M²−I=L_(3D) M. Thus every covering prime of exact group D divides L_(3D); for D=q^a and a≥2 it cannot divide L_(3D/q), since that would give T_p | 6D/q.

`nested_nine.py` verifies complete factorizations of L_(3q) for q=7,11,13,17,19,23 and of L_147/L_21 by multiplication and integer trial-division primality checks. These prove first-level counts at most 2,2,3,3,3,4 respectively, and at most four second-level primes at q=7. For q≥29, (3) with D0=29 and α=1/3 proves k_q/q<1/3. For higher powers the following three cases suffice; each coefficient is an exact upper bound certified via (3):

| q | Exact/previous initial budget | Remaining per-level upper bounds (in thousandths) | Total upper bound |
|---|---|---|---|
| 7 | 2/7 + 4/49 | 166,119,92,75,63,54,48 (levels 3–9) | 48233/49000 |
| 11 | 2/11 | 211,130,93,72,59,50,43,38 (levels 2–9) | 1207/1375 |
| ≥13 | 1/3 | 194,120,86,67,55,46,40,35 (levels 2–9) | 2929/3000 |

All three totals are strictly below one. The union-bound and CRT proof of B now applies through the ninth power, with no bound on the sizes or number of spokes. The combined A/B theorem also permits exponent-nine isolated spokes alongside degree-one squarefree two-spoke edges. These are the strongest bounds in this checkpoint; the general interacting graph theorem C remains applicable with its separate hypotheses.
