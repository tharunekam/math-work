# Removing two-prime transitions from the actual signed Euler sum

Assume a finite positive derivative at a real 0<x<1. Write T_A=(φ(A)/A−x)⁻¹, e_A=A/T_A, Q_A=1+xT_A and U_A=(log A/log T_A+1/4)/(e_A log²T_A) on the positive side. S_U(X) sums U_A over eligible positive squarefree A with T₀<T_A≤X and P⁺(A)≤T_A. As in real-successor-prime-excess.md, enlarging the prime cutoff to Q_A+T_A costs o(S_U(X)). In particular S_U(X)→∞. All offsets below refer to actual ordered prime insertions.

Take a last-two-prime path B→A=Bp₁→m=Ap₂, with P⁺(B)<p₁<p₂. Put q=Q_B, u=p₁−q and v=p₂−Q_A. For 0<κ<1, the following entire family has o(S_U(X)) total terminal U_m up to T_m≤X:

    u≥exp[(256/κ) log q / log log q],
    exp[−(log T_A)^(1−κ)] ≤ v ≤ exp[(log T_A)^(1−κ)].               (1)

Apply the displayed condition only to q sufficiently large, or discard bounded positive q with u bounded away from zero as described below. There is no denominator height bound. Both increasing and decreasing final defects are allowed. For one fixed large starting B, the aggregate of all such grandchildren is O_(x,κ)(U_B/(log q)^(κ/2)).

For each fixed θ>0 another form permits any two-sided subpower window T_A^(−η(T_A))≤v≤T_A^η(T_A), η(T)→0, if u≥q^θ. This family also weighs o(S_U). Consequently either family can be removed, together with its nonnegative matching continuous subintegral when one is specified, from any of the signed lower inequalities of signed-offset-exponent-frontier.md. The lower bound retains its original constant. The former all-power-predecessor-pair-sieve.md treats a fixed power interval for the first offset and the nearest final primes at a terminal-scale window. The estimates here charge every allowed final prime directly to its grandparent in the true U kernel.

## One row with all its multiplicities

The exact two-prime equations are

    e_A/e_B=u,       e_m/e_A=v,       Q_A=f(p₁),
    f(n)=q+q(q−1)/(n−q).

Every positive ancestor has smaller T than its descendants. Since v=T_A^o(1), p₂=1+xT_A+v=(x+o(1))T_A. From p₁<p₂ and u=p₁T_B/T_A we have u≤(x+o(1))T_B≤T_B and u≪q. Thus P⁺(B)<p₁≤q+T_B: B is in the enlarged source list. There is no discarded upper endpoint on the exponent of u. Also p₁ is comparable to T_B, p₂ is comparable to T_A, and T_B≤T_A≤C_x T_B² since u≥1. By the exact successor quotient in real-successor-prime-excess.md each step's U ratio is at most C_x divided by its offset, uniformly in arbitrarily large log denominator height. Hence

    U_m/U_B ≤ C_x/(uv).                                               (2)

At bounded T_B the conditions u≥1, v≤T_A^o(1) and p₁<p₂ bound p₁,p₂: first T_A=T_B(1+q/u) is bounded, then p₂ is bounded. B itself has all primes below p₁. Bounded ranges of η are immaterial and may be taken bounded on compact intervals. The resulting exception is finite. In (1) restricting to q above a sufficiently large constant avoids the expression log log q near zero.

## Fixed first exponent and arbitrary subpower final offsets

Use dyadic u∈[U,2U), v∈[V,2V). For U between constant multiples of q^θ and q, the strip count in all-power-predecessor-pair-sieve.md gives

    #{prime pairs in a bin} ≪_θ UV/(log q)²                           (3)

when V≥q^(−cθ), with cθ>0. In particular this holds uniformly in the subpower final range. The endpoint U≪q is valid in that proof: its k-th derivative has λN^k≫q²/(e 2^(k+1)U)≫q^(1−ρ) for bounded k and divisor e≤q^ρ, while its upper derivative still decreases by a fixed power from U≫q^θ. The second prime remains comparable to q+q²/U. The same two Selberg weights apply. One may enlarge the final interval to |p₂−f(p₁)|≤2V.

By (2), each joint bin costs O_θ(U_B/(log q)²). There are O(log q) possible first bins. With η→0 and T_A between fixed powers of q, the number of possible final bins, simultaneously for all p₁ in the row, is o(log q). The total is o(U_B) uniformly at large B. More generally one can mark any collection of o((log q)²) joint bins per B, if (3) applies on each and the prime and kernel sizes used in (2) hold. On a fixed compact final-offset band only O(1) final bins occur, improving the row to O(U_B/log q).

## A subpower first offset using explicit derivative constants

Put t=log q, g=log t. On a dyadic first bin meeting (1) we have

    exp[(128/κ)t/g] ≤ U ≤ C_x q

eventually; the factor two at a dyadic endpoint explains the slack in (1). Set k=max(3,ceil(4t/log U)), D=2^k, H₁=floor(exp(t^(1−κ/8))) and Z=floor(exp(t^(1−κ/4))). For all sufficiently large q, k≤κ g/32+1 up to the fixed floor at 3, and D≤t^(κ/16). Let d,e≤H₁ be divisors and 1≤j≤H₁ a Fourier frequency. On an interval of length N=U/d apply the k-th derivative estimate to j f(dy)/e, conjugating for negative sign. The lower and upper absolute derivatives are exactly bounded by

    λ=j q(q−1) k! d^k/[e(2U)^(k+1)],
    Λ=j q(q−1) k! d^k/[e U^(k+1)].

Thus Λ/λ=2^(k+1). We have log N≫_κ t/g and λN^k≥exp(t/2) since U≤C_x q and log e=o(t). We also have Λ²/λ≤exp(−t) eventually: k log U≥4t and the error logs from j, d^k, 2^(k+1) and k! are O_κ(g t^(1−κ/8)+g log g)=o(t).

The explicit derivative theorem bounds the normalized exponential sum by at most 11 times the maximum of (Λ/(λN))^(2/D), (Λ²/λ)^(1/(D−2)), and (λN^k)^(−2/D). Its constants are bounded independently of k; all three quantities are ≤exp(−t^(1−κ/12)) eventually, since t^(κ/48)/g→∞. The numerical constants in the exponent can be absorbed before taking q large. Erdős–Turán through frequency H₁ therefore gives normalized discrepancy O(exp(−t^(1−κ/8)/2)). In particular Z²≤H₁ and we may apply this result to all least common multiples from two Selberg weights of level Z. [Arias de Reyna, Theorem 11](https://arxiv.org/abs/2407.02094)

For d|p₁,e|p₂ the corresponding integer strip count before sieving is

    4VU/(de) + O((U/d) exp(−t^(1−κ/8)/2) + V/e + 1),

using the symmetric strip of half-width 2V. This follows by counting integer translates of an interval and applying discrepancy to its fractional endpoint, including a possible closed-endpoint mass. Expanding the two usual Selberg squares as in the earlier pair proof gives the upper bound

    4UV/G(Z)² + O(Z^8[U exp(−t^(1−κ/8)/2)+V+1]),
    G(Z)=Σ_(r≤Z) μ²(r)/φ(r) ≫ log Z.

Both candidate primes exceed Z. Uniformly in e^(−C t^(1−κ))≤V≤e^(C t^(1−κ)), this error is o(UV/t²): the ratios t^(1−κ/4)/t^(1−κ/8) and t^(1−κ)/t^(1−κ/8) both tend to zero, while log U≫t/g dominates all three sublinear powers. Consequently the prime strip has O_(x,κ)(UV/t^(2−κ/2)) pairs. The first and final dyadic bin counts are O(t) and O_(x,κ)(t^(1−κ)), respectively. Multiplying by (2) yields the claimed O(U_B t^(−κ/2)) row with every actual multiplicity retained. Summation over the enlarged starting list and truncation at a fixed starting cutoff give o(S_U(X)).

## Arbitrary compact continuations

Fix I⊂(0,∞) compact, with a uniform prime reciprocal-offset sum M(I)<4 as in pointwise-successor-offset-corridors.md. Every sufficiently high vertex has total U weight of all its I-children at most ρU for a fixed ρ<1. For either type of two-edge entry proved negligible above, all descendants reached by any number of further I-edges together have weight at most 1/(1−ρ) times the entry weight, counting all generations and only increasing the bound by dropping the terminal horizon. At bounded starting points finite exceptional initial trees have finite I-descendant total: T grows at least quadratically once large, and before crossing a fixed large T there are only finitely many possible I-children and bounded prime labels. Thus the entire region stays o(S_U) as well. Multiple representations, if any, are harmless in this upper bound.

For a fixed positive-power first offset and a compact final entry range, the stronger O(U_B/log q) bound gives O_x(1+log log log X) up to horizon, even with the arbitrary subsequent I-run. Indeed the enlarged root U total in a starting dyad Y<T_B≤2Y is O_x(1/log log Y) by real-successor-prime-excess.md. Divide by log Y and sum dyadically. If the grandparent additionally has a fixed polynomial height bound, the starting dyad costs O_x(1/log Y) by the disjoint-cylinder bound, and this entire entry-and-continuation series converges.

The conclusion is one-directional in the prime order. It leaves consecutive offsets so small that the preceding p₁ has insufficient room for this sieve, terminal offsets deeper than its strip resolution, and two-dimensional exponent families with positive logarithmic area. It does not prove the required signed upper bound on those remaining labels.
