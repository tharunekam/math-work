# The negative defect at an attained rational totient ratio

For composite n, the bound n−φ(n)≥√n is classical. MathWorld, Totient Function, equation (19), credits Sierpiński and Schinzel, and Mitrinović and Sándor. The existing Lean proof is credited below. [References](../20261205T1626Z-classical-support/classical-Lehmer-comparison.md)

Let ρ(m)=φ(m)/m. Fix positive integers a,b with 0<a/b<1. For a positive integer m write k=bφ(m)−am. Suppose a/b is attained and let D be the squarefree kernel of any integer attaining it.

## A classification without a restriction on the prime support

The squarefree integer D is unique. Indeed, two equal Euler products can have all common prime factors cancelled as factors (p−1)/p. If the two remaining prime sets differed, let P be their largest prime. On the side containing P its rational product has P-adic valuation −1. On the other side all factors have P-adic valuation zero. This contradiction proves uniqueness.

Suppose D divides m. Factor m=d t where d contains exactly the full prime powers in m at the primes dividing D, so rad(d)=D and (d,t)=1. Multiplicativity gives the exact identity

    |k| = am−bφ(m) = a d (t−φ(t)).

Here t=1 is precisely the zero-defect case. If t≥2, the defect is negative. The following classification holds with strict inequality and without a restriction on the size or number of primes in m:

    0 < |k|² < a²m  if and only if  t is a prime p and p>d.

To see this, every proper divisor u of t satisfies u≤t−φ(t). Indeed the divisors of u are proper divisors of t and Σ_{v|u}φ(v)=u. If t is composite, take t=uv with u,v<t. Both factors are ≤t−φ(t), giving t≤(t−φ(t))². For prime t one has t−φ(t)=1. Cancelling the positive common factor a²d in the displayed inequality now gives the stated equivalence. For the exceptional inputs m=dp it gives k=−ad and bφ(m)=ad(p−1) exactly. Since p>d, p is the unique largest prime factor of m and m/p=d has the exact ratio a/b. At t=4 the composite bound is an equality. This explains the strict square threshold.

Conversely, if D does not divide m, no squarefree product of primes dividing m can attain a/b. This follows from uniqueness. The short-prime prefix used in the signed incidence estimate therefore always satisfies |bφ(D₀)−aD₀|≥1 on these inputs. At an unattained rational centre the same conclusion holds for every m.

## Consequence for a strict crossing

An immediate negative crossing arises by appending a new largest prime P to a parent with ratio strictly greater than a/b and obtaining a child with ratio strictly smaller than a/b. Every such child satisfies D∤m, at every defect size. Suppose instead that D|m. If P∤D, the parent already contains all prime factors of D, so its ratio is at most a/b. If P|D, strict negativity requires at least one extraneous prime q|m with q∤D. This prime precedes P, so q<P. The parent's ratio is at most ρ(D/P)(1−1/q), strictly smaller than ρ(D/P)(1−1/P)=a/b. Both alternatives contradict strict positivity. This argument applies without the square threshold. It uses insertion of a new distinct largest prime.

In the dyadic fixed-support sectors of the signed shell count, log(m) is comparable to the maximum prime exponent M and log|k|≤M^κ with 0≤κ<1/3. The strict square threshold is automatic on the tail. Consequently the convergence statement with nonnegative growth exponents κ+11γ/9<1/3 holds at **every rational centre** for the union of positive inputs and immediate negative crossings. Use |k|≤N/2, where N=bφ(m), to make all small initial weights finite. The underlying series on these terms has weights 1/(|k| log²(2N/|k|)). The proof also bounds both signs on all integers m for which D∤m, without assuming squarefreeness.

For all negative integers in the sector, the remaining tail is an explicit family. Its weight on a pair (d,p) is exactly 1/(ad log²(2(p−1))). Here rad(d)=D, p>d is prime, and all restrictions on N=ad(p−1) and k=−ad must still be imposed. In particular a bound on a shifted-smooth-prime series would address a different question from the strict crossing estimate. The identity Σ_{rad(d)=D}1/d=1/φ(D) follows by multiplying the finite collection of geometric series Σ_{j≥1}q^{-j}=1/(q−1) for q|D. No binding of the restrictions on d and p is discarded when describing the actual residual series.

The separate Lean packet checks the divisor-gap primality equivalence, the exact neutral multiple identity and the strict square threshold in the coprime decomposition. The ratio uniqueness and the application of the previously reviewed incidence count are paper deductions. The unrestricted pointwise derivative question remains open.

## Prior Lean result

The square bound for the cototient of a composite also appears in the existing proof of oeis-a053194.R1.H1 by @ehsanmok (proof blob b6450dc8d5a2ab1ddf32169608552677592e3cbb). The coprime neutral-core identity and the crossing application above use this elementary bound. [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/96afaee5bdb1beee8496319c0513faccc76625ed/proofs/oeis-a053194.R1.H1.lean)
