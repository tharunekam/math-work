# An elementary sixth-power bound for the canonical Jacobsthal function

The proposed conclusion is `Erdos687.Y x ≤ 2^65554*x^6` for every natural x ≥ 2. The four Lean files implement the prime-counting input. The full sixth-power sieve composition still awaits Lean assembly and kernel checking. The separate degree-seven and degree-eight candidates contain complete Lean statements and proofs.

## Elementary Chebyshev constant

Set F(n) = n − ⌊n/2⌋ − ⌊n/3⌋ − ⌊n/5⌋ + ⌊n/30⌋. The function is 30-periodic. Its thirty values are zero or one, and F(1) through F(5) are one. For N = 30m the corresponding factorial ratio is

    R = (30m)! m! / ((15m)! (10m)! (6m)!)
      = choose(30m,15m) choose(15m,10m) / choose(6m,m).

The identity log(n!) = Σ_d ⌊n/d⌋Λ(d) follows by induction from the divisor sum for the von Mangoldt function. The terms with 5m < d ≤ 30m have F(⌊30m/d⌋) = 1. Every remaining coefficient is nonnegative. Hence ψ(30m) − ψ(5m) ≤ log R.

The binomial theorem gives choose(30m,15m) ≤ 2^(30m) and choose(15m,10m)·2^(10m) ≤ 3^(15m). The elementary inequality a^k ≤ choose(n,k) for ak ≤ n and a ≥ 1 gives 6^m ≤ choose(6m,m). Consequently R ≤ (2^19·3^14)^m. The rational bounds log 2 < 0.694 and log 3 ≤ 9/8 imply 19 log 2 + 14 log 3 ≤ 29.

For n ≥ 6100 take m = ⌊(n+29)/30⌋. Then n ≤ 30m ≤ n+29, 5m < n and 29m + (7/6)5m ≤ (7/6)n. Strong induction gives ψ(n) ≤ (7/6)n + 6100², using ψ(n) ≤ log(n!) ≤ n² for the initial values. Monotonicity and θ ≤ ψ imply θ(t) ≤ (701/600)t for t ≥ 2^128.

## Three block profiles

For x > 2^65536 the canonical dyadic cutoff B = 2^(2^m) has m ≥ 17. The first ten reversed blocks therefore have lower endpoints at least 2^128. Finite Abel summation with the new Chebyshev constant bounds the full reciprocal-prime mass S in each of these blocks by 5/6. For the actual outer interval (√B,x] it gives

    S₀ ≤ (701/600)(log(log x / log √B) + 1/log √B)

when x > √B. The complementary interval is empty. If B^10 > (2x)^11 the logarithm ratio is at most 20/11, and S₀ ≤ 71/100. If B² > (2x)^3 the corresponding values are 4/3 and 35/100. Both logarithm bounds have rational witnesses in `check-sixth.mjs`.

Use rank zero in the outer block. For indices 1 through 9, use rank four except for an initial segment of rank-two blocks. Its length is zero for B^10 ≤ (2x)^11, one for the remaining B² ≤ (2x)^3, and three otherwise. Use the previous factorial orders from index 10 onward. Since every prime is larger than 64 and S ≤ 5/6, the second elementary symmetric sum gives U₂ ≥ 1/2. The cubic loss is at most (5/6)^3/3. The rank-four upper envelope is at least U₂ − S³/6 ≥ 1/3, so its loss is at most (5/6)^5/40. The remaining tail is at most 2(81/256)(3/56)^4/(1−3/56). The exact rational totals in all three regimes are less than 511/512.

The modulus satisfies D ≤ 2x B^r, with 384r respectively 1543, 1159 and 871. The common fractional tail is Σ_{j≥10} 2⌊(j−1)/2⌋ / 2^j = 7/384. Combining the three endpoint conditions with B ≤ (2x)² gives D^3840 ≤ (2x)^20813, D^768 ≤ (2x)^4245, or D^384 ≤ (2x)^2126. In each pair (r,e), 3e ≤ 17r and 2^e·108^(r/3) < 2^(9r). The already formulated cubic density estimate 1 ≤ 108x q³ thus gives D < (2^18 x^6)q/512. The existing block covering theorem then yields Y(x) ≤ 2^18 x^6 above the cutoff. Below it, the degree-seven large and uniform estimates give the displayed constant 2^65554.

The near-linear canonical Erdős 687 goal remains open. The most recent archived unconditional kernel estimate is the degree-69 theorem in the original 47752557703 run.

## Complete Lean source

`SixthComposition.lean` derives the sixth-power bound above the cutoff `2^65536` and uses the seventh-power estimate below it. The 67 source identities and all 194 expected axiom reports are recorded in `contract.json`. Kernel verification is pending.
