# Residue bias of actual primes and prime-square exceptions

Let S be the distinct eligible Fibonacci shifts and B=4/(9(log φ)²). Fix a modulus m≥2. Choose L divisible by both 3 and a period of the Fibonacci pair modulo m. For each b mod m put

    ν_b = #{i,j mod L : (3∤i or 3∤j), F_i+F_j²≡b (mod m)} / (8L²/9).
    U_a = (1/φ(m)) Σ_{v mod m, gcd(v,m)=1} ν_{a−v},
    Q_a = (1/φ(m)) Σ_{v mod m, gcd(v,m)=1} ν_{a−v²}.

All three weight systems sum to one. In a fixed residue class h≡b the distinct shift count is Bν_b(log y)²+O_m(log y). Indeed the rectangles F_i,F_j²≤y/2 and F_i,F_j²≤y differ in O(log y) index pairs, each index progression contributes its proportion in the rectangles, and the [collision classification](../shift-collisions/EXACT.md) removes only O(log y) excess pairs. If ν_b=0, no eligible shift lies in that class.

Write R(n) for the number of distinct eligible odd prime residuals. Write E_c(n) for the number of composite survivors for the real threshold c√n, 0<c<1 fixed. Finally let N_a(X) count the inputs n≤X with n≡a mod m that admit a composite survivor at the additive threshold √n−ε(n), where d₀≤ε(n)=o(log n) with d₀>0 eventually. Then, with little-o on the indicated global scale,

    Σ_{n≤X, n≡a mod m} R(n)   = B U_a X log X + o(X log X),
    Σ_{n≤X, n≡a mod m} E_c(n) = 4B U_a log(1/c) X + o(X),
    N_a(X)                    = (B/2) Q_a √X log X + o(√X log X).

The last formula also holds for the number of surviving pairs (n,r) in that class and for the registered floor(√n) test. For ε(n)=λ n^(−β), λ>0 and 0<β<1/2, multiply its main term by (1−2β)². At β=1/2 the refined statement is

    N_a(X) = π(√X)/φ(m) · Σ_{v unit mod m} #{h∈S : h<2λ, h≡a−v² mod m}
             + o(π(√X)).

These formulas count every input class among all inputs. To give the rate per member of a class, multiply the displayed counts by m/X.

## Proof

For prime residuals, fix h≡b and p≡v with b+v≡a. The unrestricted upper rectangle h,p≤X and the lower rectangle h≤ηX, p≤(1−η)X have the same asymptotic after letting η decrease to zero. The prime number theorem for a fixed arithmetic progression gives the factor 1/φ(m) for each unit v. The finitely many prime divisors of m contribute O_m(log²X) incidences.

For the second formula, in the [scaled prime-pair region](SQUARE-ROOT.md) fix p≡v, q≡w with v,w units. Each scaled coordinate has prime density 1/φ(m) times the unrestricted one by the progression prime number theorem. The rectangle argument therefore gives weight 1/φ(m)² to this piece. The eligible shifts have residue a−vw. Each unit v w occurs as a product in exactly φ(m) ordered ways, so the resulting coefficient is U_a. The diagonal p=q has zero planar measure. The finitely many factors from m force bounded n because p≤q≤p/c² and n≤p²/c². The distinction between ordering the residues and restricting to p≤q is handled by applying the product measure on the triangular region before summing the residue pairs.

For the additive formula use the [additive cutoff bounds](ADDITIVE-CUTOFF.md). The total over all residue classes of nonsquares and overlaps of distinct squares is o(√X log X). Each remaining square p² from p≡v requires h≡a−v². In the complete shells the count has leading coefficient Bν_{a−v²} with logarithm log p; the progression prime number theorem gives 1/φ(m) after summing the squares. The same proof works for the two vanishing-width cases with the shell asymptotics in Sections 1–2 of the additive argument. The floor cutoff uses the exact shell h≤2p. At β=1/2 the finite shifts h<2λ each occur for all sufficiently large p.

## A change in the most frequent class modulo 3

A joint period for the Fibonacci residues and eligibility is L=24. Out of 512 eligible index pairs, the counts at shift residues 0,1,2 are respectively 176,144,192. Uniform unit residues give

| Input residue modulo 3 | Share of prime incidences and of fixed-relative-cutoff composite incidences | Share of additive-cutoff exceptional inputs |
| --- | ---: | ---: |
| 0 | 21/64 | 3/8 |
| 1 | 23/64 | 11/32 |
| 2 | 20/64 | 9/32 |

For primes the largest share is at residue 1. For the registered floor cutoff the largest share moves to residue 0, because both units modulo 3 square to 1. Each column sums to one. These bias calculations do not imply pointwise existence of a prime witness for A154258.

The independent ingredients are the [prime number theorem in fixed arithmetic progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf) and, for widths growing beyond one, the prime-pair upper bound cited in the additive-cutoff argument.

## Exact finite square counts

For X=2,000,000 the registered floor cutoff gives (6622,5969,5277) exceptional inputs in residues (0,1,2). Two algorithms agree, including a replay of every odd composite through X. At X=10¹² the prime-square sum gives (9684366,9008028,7361243). These finite counts use the exact shift set and include the prime 3 in the class of its actual square.
