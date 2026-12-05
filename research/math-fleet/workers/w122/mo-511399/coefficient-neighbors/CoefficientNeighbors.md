# Replacing one coefficient on seven five-mark curves

Fix two coefficients a,b of a known five-mark curve and vary the third coefficient c. Across all 21 such choices for the seven seed curves below, every c≤10¹⁰⁰ that retains any two of its original five inputs is included in this census. There are 4,662 occurrences across 210 pairwise conditions and 4,457 distinct models. On 16 of the 21 coefficient choices, the original third coefficient is the unique positive replacement preserving all five marks, with no upper bound on c. The individual three-mark certificates cover 45 of the 210 possible three-mark conditions.

| Coefficients | Five seed inputs |
|---|---|
| 1,2,53 | 1,8,12,25,840 |
| 1,5,26 | 1,4,24,97,17480760 |
| 1,24,97 | 1,3,5,26,3480 |
| 1,55,276 | 4,8,17,89,4870844 |
| 1,84,10333 | 2,11,122,399,45010680 |
| 1,571,27409 | 47,89,189,911,564932600111 |
| 5,24,3749 | 1,7,31,145,3432 |

## Exhaustive coefficient search at two marks

For u<v among the five seed inputs put dᵤ=sf((1+au)(1+bu)) and dᵥ=sf((1+av)(1+bv)), where sf denotes the positive squarefree part. Exactly the retained coefficients satisfy

    1+uc=dᵤ A²,     1+vc=dᵥ B².

Multiply the first by v, the second by u, and subtract. With g=gcd(vdᵤ,udᵥ), write vdᵤ/g=αs², udᵥ/g=βr² with α,β squarefree and coprime. The resulting norm equation is

    M²−D N²=L,    M=αsA,    N=rB,    D=αβ,    L=α(v−u)/g.

The known coefficient proves g divides v−u. For square D the two factors M±√D N enumerate all candidates. For nonsquare D, let h=gcd(M,N); h² divides L. Then ℓ=L/h² and n=N/h are coprime. Write M/h=ℓp+zn for the unique residue z≡(M/h)n⁻¹ modulo ℓ. Necessarily z²≡D modulo ℓ. The fraction p/n is reduced and approximates (√D−z)/ℓ with error 1/[n(M/h+√D n)]<1/(2n²). Hence p/n is an ordinary continued fraction convergent. Enumerate each h and each modular root using the prime decomposition and the Chinese remainder theorem, retaining convergents to the exact height bound on N and checking all original equations. This gives 6,225 norm solutions before the original coefficient conditions. An independent implementation using the squared norm (v−u)² agreed on all 153 initial fibers where it was compared.

The direct input test reached x≤1,048,576 on all 4,457 normalized triples and included every originating seed height multiplied by the normalization gcd. It recovered two four-mark models (1,24,2047) and (1,26,5045), in addition to the original five-mark models. Exact rational addition of the known signed points and all 2-torsion translates through signed word radius five examined 2,112,336 finite coordinates, without any upper bound on their height. Combined with the direct test it gave 3,566 models with two known positive marks, 882 with three, two with four and seven with five. Each reported ordinate squares to its original cubic value.

## Unbounded three-mark elimination with elliptic twists

For required heights u,v,w let d be the squarefree part of dᵤdᵥd𝓌, and put Q=duvw. Every permitted c lifts to a point with X=Qc on the monic twist with roots −Q/u, −Q/v and −Q/w. Indeed (1+uc)(1+vc)(1+wc)=d·square and the product of the three monic factors is a square. Transfer the point to the global minimal model. Eleven cases have conductor below 500,000. In nine cases integrality of the minimal abscissa follows directly from its affine formula. For (a,b)=(1,26), heights 1,4,97, the three square tests modulo 9 force c≡2 mod 3. For (55,276), heights 8,17,89, the tests modulo 81 force c≡1 mod 9. These are exactly the congruences required for integrality on the remaining minimal models. Enumerating complete Cremona integral-point rows proves each replacement list. The data rows are pinned by Git commit and SHA-256. The rigor of the integral-point tables is documented by Cremona and Sutherland. https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q

## Unbounded three-mark elimination with quartic Thue equations

Write 1+uc=d₁X², 1+vc=d₂Y², 1+wc=d₃Z². Eliminating c and the constant gives the homogeneous conic A X²+B Y²+C Z²=0, with coefficients proportional to ((w−v)d₁,(u−w)d₂,(v−u)d₃). The original third coefficient supplies a primitive projective point (X₀,Y₀,Z₀). Lines through that point give every point by the three quadratic forms in coprime p,q,

    F₁=−AX₀p²−2BY₀pq+BX₀q²,
    F₂= AY₀p²−2AX₀pq−BY₀q²,
    F₃= Z₀(Ap²+Bq²).

The tangent direction includes the base point. Divide their common constant content from their coefficient matrix M. Let G=gcd(F₁,F₂,F₃) and h=gcd(X,Y,Z). The largest Smith invariant H of M is a multiple of G, since H times the vector (p²,pq,q²) is an integer-linear combination of the three Fᵢ and gcd(p²,pq,q²)=1. Also h² divides gcd(v−u,w−u). Thus (|X|,|Y|,|Z|)=h(|F₁|,|F₂|,|F₃|)/G. Substituting into the first two equations gives the binary quartic

    v d₁ F₁²−u d₂ F₂²=(v−u)G²/h².

Enumerate all G|H and all eligible h, divide the constant content of the quartic, and sieve the right sides modulo prime powers on primitive (p,q). PARI/GP 2.17.2 thueinit(F,1) and thue then give unconditional complete solutions in every successful case. Direct substitution recovers and verifies the replacement coefficients. In the first 60 prescribed-height triples ordered by the code, 44 calculations completed and 16 hit individual time limits. The 44 complete cases contain 643 sieved right sides and 656 signed Thue solutions before primitive and input checks. Ten overlap the eleven independent elliptic-twist cases, with identical results.

The combined 45 complete cases have just one three-mark replacement distinct from the original. With (a,b)=(1,97) and marks 1,5,26, both c=24 and c=17480760 work, and these are the only positive coefficients distinct from 1 and 97. Checking the other two original marks proves all-five uniqueness on all sixteen fixed pairs for which a three-mark certificate exists. They are (1,2), (1,5), (1,24), (1,26), (1,53), (1,55), (1,97), (1,276), (2,53), (5,24), (5,26), (5,3749), (24,97), (24,3749), (55,276), and (84,10333).

## Replay

The code archive includes the source inputs and exact generalized-Pell, local, curve and quartic solvers. Run coefficient_primitive_norm.py 100, then coefficient_screen_input.py on its JSONL file. Build coefficient_screen.cpp using a C++17 compiler with GMP/GMPXX and run it with input cutoff 1048576. The subgroup input is built by coefficient_subgroup.py from the same text; build direct_family_words.cpp with GMP/GMPXX and run it with radius 5. The data archive contains the corresponding per-model ledgers.

Run coefficient_triples.py and coefficient_cremona.py to reproduce the minimal models and integral-point eliminations. They require a PARI/GP 2.17.2 executable at pari-local/gp-2.17 and Python with SymPy. Run coefficient_thue.py to generate the exact form and right sides for each of 210 cases. Then run solve_coefficient_thue.py 12 60 coefficient-thue-completed.jsonl in a clean directory. Wall-clock timeouts can be increased. The archived JSONL explicitly distinguishes complete computations from timeouts. The underlying argument for an unbounded case uses only a completed proof-producing call and the displayed identities. https://pari.math.u-bordeaux.fr/dochtml/html/Polynomials_and_power_series.html

No six-input example was produced by these searches.
