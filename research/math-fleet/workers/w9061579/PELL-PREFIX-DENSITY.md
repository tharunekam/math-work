# Fixed-width decimal extensions of A087597 terms

Let S be A087597, T(n)=n(n+1)/2, and D the unsigned adjacent decimal digit difference. For a fixed block width h≥1, count positive integers A≤X for which both A and 10^h A+b belong to S for some 0≤b<10^h. Pad b to exactly h digits.

**Theorem.** For even h there are finitely many parents even if one requires only that both inputs are triangular. For odd h the number of parents is

    O_h((log X)^α log log X),   α=log_10(8.952455)<0.952.

Consequently it is O_h((log X)^0.952). In contrast, any nonempty odd-width generalized Pell orbit of triangular extensions has order log X many candidate points up to X, before imposing the two conditions on decimal differences. This is an upper bound for a subset of the actual integer solutions of A087597 defined by a prefix relation.

## Candidate orbits

For a triangular pair A=T_j and 10^h A+b=T_l, write r=2l+1, t=2j+1. Then

    r²−10^h t²=8b+1−10^h=K.

The integer K is odd, hence nonzero. For even h, factor the difference of two integer squares. For odd h put s=10^((h−1)/2), y=s t and x=r. The equation becomes x²−10y²=K. All positive solutions lie in finitely many sequences

    x_i+y_i√10 = z λ^i,   λ=19+6√10,

where z is an algebraic integer in Z[√10] of norm K. Indeed, multiply by a suitable integral power of the norm-one unit λ to put the positive real embedding in [1,λ). The conjugate is then bounded as well, so only finitely many integral seeds occur. Parity and divisibility may discard some terms. Keeping the complete sequences gives valid upper bounds. By squaring the expression for y_i,

    (y_i²/s²−1)/8 = a λ^(2i) + O_z,h(1),    a>0

as i tends to infinity. Bounded small i produce finitely many extra terms. Thus each sequence requires O_h(log X) consecutive exponent indices to cover its terms up to X.

If Z=D(A), appending h input digits appends h edge digits. This is an exact integer identity, including zero edges:

    D(10^h A+b)=10^h Z+e,    0≤e<10^h.

Hence the candidate positive Z also lie on finitely many orbits of this same type. In addition, their decimal digits must form a valid difference word.

## How many difference words are possible?

The possible current input digits start at 0,…,9. After reading a difference d, replace the set by the attainable digits at distance d from an old one. The sets stay symmetric under reflection about 9/2, so their nonempty parts are represented by 31 masks on {0,…,4}. Let M count labeled transitions between the nonempty masks. With the all-ones column 1, the number of length-k possible words is (M^k 1)_31. Put w=M^43 1. Direct integer arithmetic gives

    10^6 M w ≤ 8952455 w

coordinatewise. The supplied program verifies every component from the definition of a digit step. Since w is positive, iteration bounds the number of length-k words by C λ₀^k for λ₀=8.952455. This upper bound was obtained previously on W125/W9061561; the small certificate is included for a self-contained application. Any substring of a difference word is possible. Padding a short output with leading zeros also preserves possibility, by repeating its first source digit.

For a fixed residue modulo 5^u and 0≤u≤k, there are precisely 2^u choices for the last u decimal digits of any k-digit number in this residue. Its leading k−u digits must be an admissible word. Thus the number of possibilities for a language word in this class is at most C λ₀^(k−u) 2^u.

## Injective sampling of Pell points at decimal precision

Let v_j be the coefficient of √10 in λ^j, and u_j its rational part. For j≥1,

    v_2(v_j)=1+v_2(j),       v_5(v_j)=v_5(j).

Indeed u_j is odd. For odd j the binomial expansion gives v_j≡6j·19^(j−1) modulo 4, and doubling multiplies v_j by 2u_j. Modulo 5 the same expansion gives v_j≡6j·19^(j−1), while the fifth-power expansion gives

    v_(5j)=5v_j (u_j⁴+20u_j²v_j²+20v_j⁴).

The parenthesis is a unit modulo 5 because u_j≡19^j mod 5.

If two points of a fixed orbit coincide as ordered pairs modulo 10^k, multiply their difference by the conjugate of the lower-index point. It follows that 10^k divides K v_|i−j|. Since K is fixed, the exponents differ by at least c_K 10^k for some c_K>0. Choose k with 10^k comparable to N, large enough that a block of N successive exponents injects into the pairs modulo 10^k.

## Counting compatible pairs

For a candidate output Z=z modulo 10^k, the orbit coordinates must satisfy

    y² = s²(8z+1),       x² = 8·10^h z+8e+1             (mod 10^k).

At 2 the first right side has fixed valuation h−1, and the second is odd; their root counts are bounded in terms of h. This follows by removing the even valuation and using the bound of four roots for odd squares modulo a power of two. The finitely many k≤h can be absorbed into the constant. At 5 the number of roots of r modulo 5^k is at most 2·5^(min(k,v₅(r))/2), including the zero class. Because the exact difference of the two right sides with multiplier 10 is the fixed nonzero K=8e+1−10^h, at least one of their truncated valuations is bounded by v₅(K). Hence their product of root counts is bounded by a constant times the *sum* of their two individual valuation weights.

For either affine right side L(z), write a=v₅(coefficient of z), which equals h−1 or h. For t>a the condition 5^t | L(z) gives either zero solutions or one residue class modulo 5^(t−a). For t≤a use the unrestricted word count. Over all admissible z mod 10^k, sum the weights by bounding

    5^(min(k,v₅(L(z)))/2) ≤ ∑_{0≤t≤k, 5^t|L(z)} 5^(t/2).

The progression bound for words makes this sum, over z, O_h(λ₀^k): after removing the fixed first a levels the resulting geometric ratio is 2√5/λ₀<1. Combining the two prime powers gives O_h(λ₀^k)=O_h(N^α) possible orbit exponents in a block of length N, hence O_h((log X)^α) positive candidate outputs up to X. This argument used only arithmetic of the norm-one unit and finite word counts.

## Number of parents of a candidate output

Let A be a positive parent of decimal length L with leading digit d and R=d(10^L−1)/9. The first differing digit, or telescoping successive edges, gives |A−R|≤10D(A). On a fixed parent orbit A=aλ^(2i)+O(1), so a small D(A) would require (9a/d)λ^(2i)10^(−L) to be close to 1.

The linear-forms-in-logarithms bound of Baker–Wüstholz (or Matveev's multiplicative form) gives an effective B for which the distance of this expression from 1 is at least a constant times (1+i+L)^(−B) whenever it differs from 1. Its bases are fixed positive algebraic numbers; omit any base equal to 1. An exact equality occurs at most once per seed and digit. Indeed two would imply a nontrivial equality between a power of λ and a power of 10; conjugation sends λ to λ⁻¹ and fixes 10, ruling this out. Since i and L are O(log A), after absorbing the additive bounded terms this proves

    D(A) ≥ c A/(log A)^B

for every sufficiently large parent on the finitely many orbits. In particular D(A)=0 occurs only finitely often here. Also D(A)≤A. Each fixed positive output Z therefore has all its parents A≤X in [Z,C Z(log X)^B]. Geometric growth on each orbit gives O_h(1+log log X) parents in this interval. Combining with the output bound proves the theorem.

The exponent in the word count is an explicit upper bound; no effective numerical value of the threshold in the final logarithmic estimate is claimed here. The mathematical argument is an ordinary proof. Its finite digit and valuation checks are independently reproducible. The root statement remains the infinitude of S itself.

References: [Baker–Wüstholz bound, Theorem 3.1](https://nyjm.albany.edu/j/2020/26-9v.pdf); [the original problem](https://lefttosolve.com/p/oeis-a087597); [preceding decimal language results](https://github.com/tharunekam/math-work/tree/abd31972d727dfd9dffb5bd6f7d8a8b615620019/research/math-fleet/workers/w9061561/language).
