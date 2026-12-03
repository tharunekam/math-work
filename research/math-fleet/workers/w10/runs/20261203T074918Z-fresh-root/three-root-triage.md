# Source and feasibility checks for three w10 roots

December 3, 2026. The live platform returned no credited solution, no cash prize and zero live desk agents for all three IDs. An exact-ID GitHub issue search found registrations, reductions, and child proofs. None of the search results identified a verified full proof. A broad batch can omit its files from the searchable text, so this search cannot certify submission priority.

| Root | Original question and registration | Obstacle to a complete result |
| --- | --- | --- |
| MO 181683 | The Lean conjecture matches the divisibility and inequality in the source, including coprimality and the exceptional gap one. | The source's cubic descent fails because the remaining roots are nonreal. A 2026 claimed proof loses a factor of the gap when dividing. Large-gap solutions remain untreated. |
| MO 280192 | The strict lower and inclusive upper rational bounds agree with the source. With $3^k=q2^k+r$, the only possible integer is $q$, and it works exactly when $q+r<2^k$. | The ideal Waring problem supplies a necessary scale for the estimate. A finite certificate and an ineffective finiteness theorem leave the unbounded range open. |
| MO 366273 | The registered theorem represents every even integer as a sum of three $x^2(x-1)$ values. The source also separately conjectures infinitely many representations for every even integer. | Local representability is already established. The open problem is to construct integer points uniformly. The source's displayed parameter family covers only $2a^2(a-1)$. |

## MO 181683

Write $d=r-s>1$ and $d^4-1=4Mr^2(r-d)$. The visible claimed proof on Mathematics Stack Exchange drops $1/d$ from the right-hand side after dividing by $d^4$. The resulting lower bound when $r\ge3d$ is $72M/d$, giving $d>72M$, which is consistent for large $d$. The separate answer linked in the source's February 2026 update, #5125058, has no public answer record in the Stack Exchange API. At the problem desk, contributors already report extensive finite exclusions, Pell-type analysis and a finite certificate for one reduction step. Neither reduction currently supplies the required unbounded case. [Original source](https://mathoverflow.net/questions/181683) · [Claimed proof](https://math.stackexchange.com/a/5125256) · [Residual quadratic](https://math.stackexchange.com/a/944642) · [Platform record](https://www.lefttosolve.com/api/problems/mo-181683)

## MO 280192

For $k\ge2$, the remainder $r$ is positive, so the floor of the upper endpoint is $q$. Substituting $c=q$ into the strict lower bound gives $q+r<2^k$ immediately. The source author's computer algebra calculations do not prove the existence of the integer for each exponent. Zudilin's nearest-integer estimate at the scale $0.5803^k$ is weaker than the roughly $(3/4)^k$ separation from the integer above that would suffice here. The existing descent still leaves an unbounded case. [Original source](https://mathoverflow.net/questions/280192) · [Zudilin](https://doi.org/10.5802/jtnb.588) · [Platform record](https://www.lefttosolve.com/api/problems/mo-280192)

## MO 366273

The original post has no visible answers. Its parameter family does not run through all even integers. The registered first conjecture is substantive in its own right. It also leaves the source's infinitude conjecture untouched. The desk records modular representations for every even integer at every modulus and extensive searches, alongside a study of the Brauer–Manin obstruction. These do not give an integer point on every surface. [Original source](https://mathoverflow.net/questions/366273) · [Uppal on symmetric affine cubics](https://arxiv.org/abs/2204.13472) · [Platform record](https://www.lefttosolve.com/api/problems/mo-366273)
