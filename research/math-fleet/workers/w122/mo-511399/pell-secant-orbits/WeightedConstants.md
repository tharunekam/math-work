# Two constant inputs in a weighted Pell construction

Suppose 1+ax=eA² and 1+bx=fU², with e,f positive squarefree integers. Allow two candidate heights to have the same square classes e,f. For a rational ratio p/q let S=qU+pA and ℓ=ebq²−fap². The coefficient C=(efbS²−ℓ)/(fp²) satisfies

    e(fSU−q)² = f p²(1+Cx).

Replacing (A,U) by the second signed point with S=qU′−pA′ proves the same assertion at its height. The full three-factor product is a rational square. If all coefficients and the input are integers, its square root is integral.

The conic is T²−efab S²=ℓ(b−a), with T=fapU+ebqA. When ℓ>0, the two possible constant positive inputs on this conic are M=fp²/ℓ and L=aM/b. The quadratic square-class argument in Construction.md applies verbatim. At M the remaining test is that f(1+bM) be square. At L the test is that e(1+aL) be square.

## Necessary arithmetic for two integral constants

Write a=gA₀ and b=gB₀ with coprime A₀,B₀. If both M,L are integral, then M=B₀m, L=A₀m. Put z=gm. Thus e and f must be the kernels of 1+A₀²z and 1+B₀²z. The required ratio has square (p/q)²=eB₀²z/[f(1+A₀B₀z)]. Consequently z(1+A₀²z)(1+B₀²z)(1+A₀B₀z) must be square. Since z is coprime to every other factor, write z=h². A necessary seed consists of integers u=A₀h<v=B₀h such that

    (1+u²)(1+v²)(1+uv)

is a square. The three exact searches below give exclusions on their stated domains.

**First coefficient range.** Put e=sf(1+u²) and d=sf(1+uv). Any prime dividing d divides 1+u². Indeed if it instead divides 1+v² then uv≡−1 gives u²≡v²≡−1 modulo that prime. Test every squarefree product of primes dividing 1+u². The required kernel of 1+v² is f=sf(ed), so v²−f t²=−1. For nonsquare f, all positive solutions are odd powers of the least positive negative-norm unit in the integral order Z[√f], when it exists. Continued fractions detect its existence by the parity of the first period. The split case f=1 gives no positive solution. Every resulting v is checked for 1+uv=d w². All 1≤u≤300000 and u<v≤10^150 gave no seed after 74,594,657 candidate powers. Independent direct comparison of all negative Pell solutions through v=100000 covered 3,041 squarefree fields.

**Square-class range at large heights.** Write e=ka and f=kb with coprime a,b. Then d=ab. For any prime dividing a, both u² and v² are −1 modulo the prime and v≡u, because uv≡−1. Therefore a divides t in 1+v²=f t². Similarly b divides s in 1+u²=e s². In addition u≡v modulo ab. All negative-unit sequences for e,f≤20000 were compared through max(u,v)≤10^350 with min(u,v)>300000, after these exact divisibility filters. The 2,382 participating fields gave 45,295 values. There were 1,352,308 admissible comparisons after divisibility and residue matching, and 1,624 exact final square tests. None succeeded.

**All sizes at bounded gap.** Mixed parities give 2-adic valuation one in the product, so write u=m−h,v=m+h for integers m>h≥1. Put k=h²−1 and n=m²−k. Then the target product is F=n³+4h²n. With J=2m³−3km, one has

    4F−J² = (3k²+16h²)m²−4k(k²+4h²).

For m≥h⁴+2h²+3=k²+4h²+2, J>0 and this difference is strictly between 0 and 2J. For the lower bound use m²≥2k, giving 3k²m²≥6k³ and 16h²m²≥16h²k, with strict positivity also at k=0. For the upper bound use 4m−6k/m>3k²+16h². This places 4F strictly between J² and (J+1)². The h=1 case also follows for every m>1 from m⁴<m⁴+4<(m²+1)².

Since n divides F and F=n(n²+4h²), its squarefree kernel d divides 2h. Thus m²−d w²=k. For d=1 enumerate factor pairs of k. Otherwise take g=gcd(m,w) with g² dividing k and N=k/g². The reduced denominator w/g is invertible modulo N. For r²≡d modulo N and m/g≡r(w/g) modulo N, the reduced rational ((m/g−r w/g)/N)/(w/g) has distance 1/[(w/g)(m/g+√d w/g)] from (√d−r)/N. Legendre's criterion enumerates it via convergents. The only positive-height case w=0 would have m²=k<h², impossible here. Prime-power roots use Hensel lifting and Chinese remaindering, including singular primes dividing squarefree d. Exact tests on every surviving center settle all gaps 1≤v−u≤200000 without an independent bound on u or v. There was no seed in 4,638,124 center visits. A direct center enumeration through the derived height bound agreed for all 23 half-gaps 2 to 24.

The code files are small-first.mjs, small-fields.mjs and bounded-gap.mjs. The receipt gives all shard bounds and counts. The condition with larger first coefficient, larger relevant square classes and wider gaps remains open.
