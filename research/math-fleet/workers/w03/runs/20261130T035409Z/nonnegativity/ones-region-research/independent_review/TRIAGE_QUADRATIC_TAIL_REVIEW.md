# Independent review: quadratic tail and refinement obstruction

**Verdict: PASS for all three stated ordinary mathematical results, at the exact frozen report hash.** No correction is required. This review does not claim Lean verification, a theorem for the whole ones-present region, or general nonnegativity.

Reviewed report: [QUADRATIC_TAIL_AND_REFINEMENT_OBSTRUCTION.md](../QUADRATIC_TAIL_AND_REFINEMENT_OBSTRUCTION.md), SHA256 `4fd7efc3bb83dcf2b108943027a3f63c5fd93035817b886017562998deebcd97`. Author manifest SHA256 `15572d094f1826d906427d7b4420e51c71b45175a5fa2d8df7497b63677b9110`. Reviewer: `/root/github_triage`; author: `/root/integrality_review`.

## 1. Definitions and normalization

I checked the proof against the literal finite divisor moment, rather than assuming the displayed local formula. A part equal to one contributes $c_d(1)=\mu(d)$, killing every nonsquarefree divisor. For squarefree $d$, the prime factor of $c_d(k)$ is $p-1$ when $p\mid k$ and $-1$ otherwise. Since the total number of parts is even, the product over the parts is $(-1)^{\nu_p}(p-1)^{\nu_p}$. Dividing the weighted two-term divisor sum by $1+1/p$ gives exactly

$$J_p=\frac{p+(-1)^{\nu_p}(p-1)^{\nu_p}}{p+1}.$$

An unused prime has $\nu_p=0$ and contributes one. Thus newly admitted primes as $r$ increases do not change a fixed excess pattern. For $r>\delta$, a partition of $r+\delta$ into $r$ parts must have a one. Writing its non-one parts as $a_i+1$ gives a partition of $\delta$, with $s$ non-one parts and exactly $r-s$ ones. The factor $(r-s)!$ is consequently present exactly once; there is no further $r!$.

## 2. Universal quadratic bound

The parity of the number of even non-one parts equals the parity of $\delta=\sum_i(k_i-1)$, so $J_2=\alpha_\delta>0$ for every pattern. Keeping this exact factor is essential to the stated constant.

For odd primes, $|J_p|\le(p-1)^{\nu_p}$. With $u(k)=\prod_{p\mid k,\ p\text{ odd}}(p-1)/k$, one has $u(k)\le1$. The stronger bound $u(k)\le\frac12(4/3)^{k-2}$ is exact at $k=2,3$, directly true at $k=4$, and follows from $u(k)\le1<32/27$ for every $k\ge5$. This is a proof for every integer $k$, not an extrapolation from checked values.

The unordered multiplicity sum is $\binom{\delta-1}{s-1}/s!$: each multiset has $s!/\prod t_a!$ ordered versions, while the total number of positive ordered compositions is $\binom{\delta-1}{s-1}$. Thus the report's absolute weight bound preserves both required factorials.

A negative pattern needs an odd prime with odd $\nu_p\ge3$; the cases $\nu_p=0,1$ and every even $\nu_p$ give positive factors. Three divisible parts each have $k_i\ge3$, so the deficit $j=\sum_i(k_i-2)=\delta-s$ is at least three. Dividing the negative mass at deficit $j$ by the all-twos term gives exactly

$$\left(\frac83\right)^j\frac{(\delta)_j\binom{\delta-1}{j}}{(R+1)\cdots(R+j)},\qquad R=r-\delta.$$

The three elementary estimates in the report reduce this to $y^j/j!$, where $y=8\delta(\delta-1)/(3(R+1))$. If $y\le3/2$, the first possible term is at most $9/16$ and all subsequent ratios are at most $3/8$. Hence the finite negative tail is at most $9/10$ of the retained positive term. The claimed lower bound and its strict positivity follow.

All edge cases are covered: $\delta=1$ gives $y=0$ and an empty tail; more generally an upper limit below three gives an empty sum. The separate $\delta=0$ identity is $Q_{r,r}=1/r!$ for even $r\ge2$. The proof does not include $r=\delta$, where the all-twos pattern loses its one. The sufficient condition $r\ge2\delta^2$ gives $r>\delta$ and threshold slack at least $2\delta^2+7\delta+9>0$.

## 3. Obstruction and compensation

The original pattern has total $r+23$ and local moment $-35/24$. For even $r\ge24$, it lies strictly inside $r+23<2r$. The only available non-one part values are five and six, so the four unordered nontrivial replacements listed by the author are exhaustive. Their moments are respectively $-413/72$, $-35/24$, $-5/72$, and $-29/72$ in the report's row order. Every child retains a one, and every individual contribution has a positive denominator. This establishes the stated immediate-refinement obstruction.

The two-step pattern has moment $49/24$, and its denominator constants are $115200$ versus $64800$ for the original. The contribution ratio is exactly $63(r-5)(r-6)/80$. The minimum in the stated even $r\ge8$ domain is $189/40>1$; the displayed positive pair identity has the correct coefficient $7/311040$. This domain is valid even when $r\le23$: these particular partitions still contain ones. It is not an assertion that every partition then contains a one.

A global allocation would have to control reuse of compensators. Neither the pair lemma nor this review supplies such an allocation.

## 4. Independent bounded verification

[TRIAGE_verify_quadratic_tail.py](TRIAGE_verify_quadratic_tail.py) checks every frozen hash and the two prior-input hashes. It evaluates the six displayed moments directly from $c_d(k)=\sum_{a\mid\gcd(d,k)}a\mu(d/a)$ over the eight divisors of 30, using exact rational arithmetic. This is independent of the author's local-factor routine. Unused prime factors cancel against the normalization; nonsquarefree terms vanish because of the one. The script also exhausts the four refinement types and checks the denominator, boundary, ratio, and geometric-tail constants.

The result is [TRIAGE_TARGETED_EXACT_RESULT.json](TRIAGE_TARGETED_EXACT_RESULT.json). No author file was modified or executed, no remote operation or Lean run occurred, and no parameter-range scan was used. The universal theorem rests on the proof reviewed above, not on these finite identity checks.
