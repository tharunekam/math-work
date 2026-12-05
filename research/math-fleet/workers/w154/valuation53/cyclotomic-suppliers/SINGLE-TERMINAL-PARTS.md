# Classification of free components with a single Mersenne terminal

Let n be an even unitary perfect number and write a=v₂(n)=2ᵗm with m odd. Allocate the factors of 2ᵃ+1 and their ordinary descendants as in [the divisor-budget argument](GENERAL-DIVISOR-BUDGET.md). An ordinary prime divides n exactly once. A component is free when neither its binary factor nor any of its ordinary successors supplies a repeated odd prime. Each terminal of a free component is an ordinary Mersenne prime. Write M for the total number of ordinary Mersenne primes of n and R for the sum of the exponents of its repeated odd primes.

The following list gives **every possible free component with exactly one terminal**, across all divisors d of m. Each entry occurs among the known unitary perfect numbers.

| t | d | Ordinary primes in the component, from root to terminal |
|---|---|---|
| 0 | 1 | 3 |
| 1 | 1 | 5, 3 |
| 1 | 3 | 13, 7 |

Consequently, if E counts the listed components that actually occur, then

    M ≥ 2(τ(m)−R)−E.

Here E≤1 for t=0, E≤1+[3 divides m] for t=1, and E=0 for t≥2. The number of charged components is at most R, and different free components use distinct ordinary terminals. These two facts give the inequality immediately from the classification.

## A single path and its binary expansion

A finite rooted forest with exactly one terminal is one path. Write its primes in increasing order v₁,…,vₙ. Then v₁+1 is a power of two and vᵢ₊₁+1=2^gᵢ vᵢ for positive integers gᵢ. Define Kᵢ=∑_{j≤i}v₂(vⱼ+1) and Wᵢ=∏_{j≤i}(vⱼ+1)/vⱼ. Cancellation gives vᵢWᵢ=2^Kᵢ. Moreover

    1/Wᵢ₋₁ − 1/Wᵢ = 1/(vᵢWᵢ) = 2^(−Kᵢ),    W₀=1.

The Kᵢ strictly increase. This identity identifies the finite binary expansion of 1−1/Wₙ with the actual vertices of the path. It also gives the path bound Wₙ<(z+1)/(z−1) for a path ending at terminal z. The same bound holds for any segment starting at prime z and going toward its ancestors, since its ith vertex is at least 1+2ⁱ(z−1) and the resulting product telescopes.

The [divisor-budget proof](GENERAL-DIVISOR-BUDGET.md) already covers odd a: no component d>1 is free, and d=1, if free, is {3}. For even a it also handles d=1: each free d=1 yields an even unitary perfect number with squarefree odd part and binary exponent 2ᵗ. Graham's classification permits only t=1, with component {5,3}. Below assume t≥1 and d>1.

Set s=d/rad(d), X=2ᴸ with L=2ᵗs, B=2^(2ᵗ), C=Φ₂d(B) (the subscript is 2d), and H=C/B^φ(d). L is even, so either X=4 or X≥16. For an odd number of prime divisors of d, freeness gives WₙH=1 and every vertex exceeds X. Thus hᵢ=Kᵢ−L is positive and

    U = X(1−H) = ∑ᵢ 2^(−hᵢ).

The vertices are recovered from the heights: v₁=2^(L+h₁)−1 and vᵢ₊₁=2^(hᵢ₊₁−hᵢ)vᵢ−1.

## An odd number of distinct prime divisors

The earlier bounds H>(X−1)/X and 1−H≥[1−1/(X(X−1))]/(X+1) give 1−2/X<U<1. In particular all the binary places 1,…,L−1 occur. If L≥3, this requires

    cᵢ = 1+2ⁱ(X−1) prime for each i=1,…,L−1.

The [prime-chain obstruction](PRIME-POWER-ROOTS.md) uses only these first L−1 places. Indeed for L=Dv with D its largest power-of-two divisor and odd v≥3, i=2D−1≤L−1 gives proper divisor 2ᴰ+1. For L=4 and 8, take (i,factor)=(3,11) and (1,7). For L a power of two at least 16, some i≤10 has proper divisor 11, since 2 generates the nonzero residues modulo 11 and 10 does not divide L. This excludes every L≥3.

It remains to analyze X=4, where d is squarefree. Put u=1/4. The Möbius product for (1+u)H has its nonconstant factors at odd exponents c≥3. Their total absolute logarithm is at most ∑_{c odd≥3}uᶜ=1/60. Hence H≤(4/5)/(1−1/60)=48/59, and U≥44/59>5/8. It follows that h₁=1, giving terminal 7. If h=2 were absent, h=3 would have to be absent too: a jump from 1 to 3 would give 4·7−1=27. All remaining places ≥4 have total weight strictly less than 1/8, contradicting U>5/8. Thus 13 immediately supplies 7.

If 3 divides d, C₃=13 already supplies the ordinary prime 13. Different components cannot supply the same ordinary prime, so d=3; its full component is exactly {13,7}. Conversely this component is free whenever both 13 and 7 occur ordinarily.

If 3 does not divide d, all nonconstant factors in (1+u)H have exponents c≥5. The same log bound improves to δ=1/960. Using 1−δ≤exp(−δ) and exp(δ)≤1/(1−δ) yields

    101/128 < 4[1−(4/5)/(1−δ)] ≤ U ≤ 4[1−(4/5)(1−δ)] < 13/16.

Given the occupied places 1 and 2, neither place 3 nor 4 is possible, since even place 4 would give weight at least 13/16. Place 5 must occur: without it all places ≥6 together weigh less than 1/32. At least one of places 6 and 7 must occur, since the sum through place 5 is 25/32 and the tail from place 8 weighs less than 1/128. The vertex at place 5 is 8·13−1=103; its next vertex would be either 205 or 411. Both are composite. This excludes the remaining odd-support cases.

## An even number of distinct prime divisors

For an even number of prime divisors the earlier result gives Wₙ=2/H and ensures that a free part contains the ordinary terminal 3. In fact H<1+1/X. In the normalized Möbius product for H/(1+u), with u=1/X≤1/4, the first factor is (1+uˡ)⁻¹ for the least prime l dividing d. The logarithm of the product of the remaining factors is at most u^(l+2)/(1−u²). This is smaller than uˡ/(1+uˡ)≤log(1+uˡ), proving the claim. Consequently Wₙ>2/(1+u).

On a single path beginning with 3, if 5 is absent the next prime is at least 11. The segment bound gives Wₙ<(4/3)(12/10)=8/5, also valid for the singleton. If 5 follows 3, the next prime is at least 19 since 2·5−1=9 is composite. Hence Wₙ<(4/3)(6/5)(20/18)=16/9, also valid for the two-vertex path. When X≥16 the lower bound Wₙ>32/17 contradicts either alternative. When X=4, the ordinary prime 5, if present, is already supplied by C₁=5; it cannot belong to this free part at d>1. The lower bound Wₙ>8/5 excludes the remaining path.

The classification is a written theorem using Graham's squarefree result and the earlier component identities. The exact arithmetic replay below checks the inequalities, binary obstructions and components in the five known examples. A full Lean formalization of the classification is pending.

```sh
python3 verify_single_terminal_parts.py
```
