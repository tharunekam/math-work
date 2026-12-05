# Fibonacci moduli with recurring intervals that force a large prime

Write F₀=0, F₁=1, Fₙ₊₂=Fₙ₊₁+Fₙ. Put S={F_s+F_t² : s,t≥0}. The following are unconditional intermediate results for A154258. A representation means an actual equality n=p+F_s+F_t² with p a positive prime. The original all-input conjecture remains open.

## Two exact gaps modulo every odd-index Fibonacci number

For every odd ℓ=2k+1≥9, put M=F_ℓ, L=F_{ℓ−4}+F_k², and U=F_{ℓ−2}+F_{k−1}².

In the representatives 0,…,M−1 of S modulo M, **L and U are consecutive**, as are M−U and M−L. These are the **unique two largest cyclic gaps** in this residue set. For each representative r with L<r≤U and every n≡r mod M, every representation has p≥r−L. Indeed for 0<p<r−L the integer r−p lies strictly between L and U. Reflection gives p≥r−(M−U) for M−U<r≤M−L. In particular on each entire class r=U or r=M−L every prime witness has p≥U−L.

With φ=(1+√5)/2, Binet's formula gives L/M→φ⁻⁴+φ⁻¹/√5≈0.4222912360 and U/M→φ⁻²+φ⁻³/√5≈0.4875388203. The difference tends to 0.0652475842. For ℓ≥23 our rational estimates also give L/M<0.43 and U/M>0.48. Therefore each of the two recurring intervals of classes [0.47M,0.48M] and [0.56M,0.57M] forces p>0.04M. The inequalities for the reflected interval use L/M<0.43 and U/M>0.48. The same inequalities for 9≤ℓ≤21 can instead be read separately from the exact endpoints where applicable.

### Signed reduction

Let Q be the Fibonacci matrix with rows (1,1) and (1,0). Its powers have off-diagonal entry F_n for all integers n, extending by F₋ⱼ=(−1)ʲ⁺¹Fⱼ. The usual matrix identity gives Q^ℓ≡cI modulo M, with c=F_{ℓ−1} a unit. Taking determinants yields c²≡−1 since ℓ is odd. Thus Q^{2ℓ}≡−I and Q^{4ℓ}≡I. From Q^{ℓ−j}≡cQ^{−j} one gets cF_j≡(−1)^{j+1}F_{ℓ−j}. In particular F_{ℓ−j}²≡−F_j². All ordinary residues are precisely the signed F_i for 0≤i<ℓ. All squared residues are precisely the signed F_j² for 0≤j≤k. Both signs are attained: translation of an ordinary index by 2ℓ negates its value, and translation of a squared index by ℓ negates its square. Consequently the raw shifts modulo M are precisely ±F_i±F_j² with these ranges, with independent signs. This reduction also applies to positive indices, since both sequences repeat.

### Certificate for adjacent endpoints

For k≥11, both u=F_{k−1}/F_k and v=F_{ℓ−1}/F_ℓ belong to [6179,6182]/10000. The seed is F₁₀/F₁₁=55/89. The update x↦1/(1+x) preserves the interval by two cross-multiplications. The four largest ordinary coordinates F_{ℓ−i}/M for i=1,2,3,4 are v,1−v,2v−1,2−3v, while the remaining ones are at most 5v−3. The successive ordinary bands, in units of 1/10000, are

    [6179,6182], [3818,3821], [2358,2364], [1454,1463], [0,910].

The identity M=F_k²+F_{k+1}² shows that the three largest squared coordinates F_{k−j}²/M for j=0,1,2 have numerators 1,u²,(1−u)² over 1+(1+u)². The rest have numerator at most (2u−1)². Enclosing all four by cross-multiplication yields

    [2760,2768], [1052,1060], [400,408], [0,157].

A signed sum has magnitude below 1. To meet [0.42,0.49] modulo one it must meet [0.42,0.49] or [−0.58,−0.51] in its ordinary real representative. Of the 5×4×4 band and sign choices, only the following survive. Set A_i=F_{ℓ−i}, B_j=F_{k−j}²; the representatives shown below are in integer units.

| Ordinary band | Square band | Reduced representative | Value |
| --- | --- | --- | --- |
| 1 | 1 | M−A₁+B₁ | U |
| 1 | 2 | M−A₁+B₂ | L |
| 2 | 1 | A₂+B₁ | U |
| 2 | 2 | A₂+B₂ | L |
| 3 | 0 | M−A₃−B₀ | U |
| 4 | 0 | A₄+B₀ | L |

For the equalities, M−A₁=A₂. Next B₀−B₂=F_{k−1}(F_k+F_{k−2})=F_{2k−2}=A₂−A₄. Finally B₀+B₁=F_{2k−1}=F_{ℓ−2} and M−A₃−A₂=F_{ℓ−2}. The displayed bands put 0.42M<L<0.43M<0.48M<U<0.49M. Both endpoints are raw shifts by definition; the only other possibilities in this interval have just been eliminated. The signed reduction gives the reflection as well. The seven odd cases 9≤ℓ≤21 are settled by exhaustive exact periods in the accompanying verifier; for example ℓ=9 gives (M,L,U)=(34,14,17).

### The remaining cyclic gaps are smaller

For k≥11, put A₅/M=5v−3 and A₆/M=5−8v. The following increasing chain consists of actual signed raw residues, in order from zero to L:

    0, A₆, A₂−B₀, A₄, B₀−A₅, A₃, B₀, B₀+A₆, A₂, L.

The same rational enclosures above give a strictly positive difference less than 0.060M at every step. They also give U−L>0.060M and 0<M−2U<0.060M. Together with U, M−U and the reflected chain, these actual points divide the whole circle into subintervals. Except for (L,U) and (M−U,M−L), every subinterval has length strictly below U−L. The seven smaller cases have exactly the same conclusion by explicit period enumeration. It follows that U−L also equals the global maximum, over classes r, of the least *positive integer* residue r−s with s∈S modulo M; this maximum is attained exactly at r=U and r=M−L. For an endpoint, positivity excludes the zero residual. No corresponding upper bound on the least *prime* residual is needed here.

## Near-full recurring obstruction at every sublinear prime scale

For all odd ℓ→∞, let Y≥0 with Y/M→0. The proportion of classes r mod M in which there is **any** raw shift within circular distance Y of r tends to zero. Hence in a proportion 1−o(1) of whole classes, every representation of every n≡r mod M has p>Y. In particular one can take Y=M/g(M) for any fixed positive growth function g(M)→∞, however slowly.

For an explicit bound, write η=max(Y/M,1/M) and assume η≤1. Replace each positive ordinary or squared coordinate smaller than ηM by 0. The remaining positive coordinates number at most 2⌈log₂(1/η)⌉+4 in each set including 0, because F_{i+2}≥2F_i for i≥1 and the largest coordinates are ≤M. The squared coordinates have at least the same growth. The signed reduction covers the Y-neighborhood of S by at most 4(2⌈log₂(1/η)⌉+4)² cyclic arcs of radius 3ηM. Each arc contains at most 6ηM+1 integer residues. Dividing by M gives O(η(1+log(1/η))²), which tends to zero. This step applies to all positive integer residuals, so it requires no estimates on primes near zero.

## Every class genuinely occupied on prime-index moduli

Let ℓ≥7 be prime and M=F_ℓ. Fix any target r modulo M, any squared index t≥0, and any ordinary-index progression s=a+6j, j≥0. In **every block of 2ω(M)+1 consecutive j** at least one s satisfies gcd(r−F_s−F_t²,M)=1. Here ω counts distinct prime divisors. The conclusion allows the choice of a positive, arbitrarily large witness index s.

For each prime q|M the least positive Fibonacci zero index modulo q is ℓ: the strong divisibility identity gcd(F_m,F_n)=F_gcd(m,n) excludes any smaller zero, and it also shows that q|F_d implies ℓ|d. The ordered states (F_s,F_{s+1}) modulo q are distinct on any ℓ consecutive j in this progression. A repeated state implies Q^{6(j₂−j₁)}(1,0)=(1,0) modulo q by invertibility, hence q divides F_{6(j₂−j₁)}. As ℓ is coprime to 6 this contradicts 0<j₂−j₁<ℓ. Cassini says F_{s+1}²−F_sF_{s+1}−F_s²=(−1)^s. Fixing F_s=r−F_t² mod q gives a monic quadratic for the next coordinate, since s has fixed parity. There are at most two roots in the prime field. Thus at most two members of any such block are forbidden by each q.

The modulus M is odd since 3∤ℓ. Also F_ℓ<3^{(ℓ−1)/2} by F₃=2 and F_{n+2}<3F_n for n≥3. As 3^{ω(M)}≤M, the proposed block of 2ω(M)+1 has length at most ℓ. At most 2ω(M) members are excluded by the union bound. More generally, over a full ℓ-member progression block the proportion excluded is at most 2ω(M)/ℓ=O(1/log ℓ): the product of ω(M) distinct primes is at least (ω(M)+1)!, whereas log M=O(ℓ).

For every r **and either target parity**, choose a mod6 with the required parity of F_s+F_t² for odd p (F_s is even exactly when 3|s). Choose a legal s by the block argument, and set h=F_s+F_t². Dirichlet's theorem gives infinitely many genuine prime p≡r−h mod M. The represented integers p+h occupy r and have the prescribed parity apart from the possible prime 2. For fixed M,r,t and parity the prime number theorem in arithmetic progressions gives asymptotically X/(φ(M) log X) such inputs ≤X for this single seed. The asymptotic is taken with its progression fixed. In particular BOTH exact-gap endpoint classes contain infinitely many represented inputs of each parity while every prime witness on every input in either class is ≥U−L. Likewise the 1−o(1) recurring classes of the preceding section are all genuinely occupied, including with any specified squared index.

## Reproducibility

Run `node modular-shift-gap.mjs` and compare its JSON output with `modular-shift-gap-results.json`. The checker tests every rational bound and all 80 signed band choices using integers, enumerates both gaps in complete periods for odd indices through 21, and independently compares the entire signed and raw sets for additional indices through 401. It also checks the prime-factor fiber bound on several small moduli. It records the exact small examples S mod 21 omits 15 and 16, and S mod 48 omits 20 and 39. These two examples explain why adding another prime to an all-shift-residue semigroup can require new compatibility arguments. The accompanying Lean module states the finite signed-band classification and the general transfer from a modular gap to a lower bound for every positive residual. The rest of the general result is proved above. The workflow records the actual Lean kernel result separately.

Classical inputs: Fibonacci matrix addition, Cassini and strong divisibility; Dirichlet and the prime number theorem in fixed arithmetic progressions. For background on Fibonacci rank of apparition see [The prime divisors of Fibonacci numbers](https://msp.org/pjm/1961/11-1/pjm-v11-n1-p31-s.pdf).
