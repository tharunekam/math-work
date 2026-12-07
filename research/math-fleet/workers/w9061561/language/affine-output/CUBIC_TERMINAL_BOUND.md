# Cubic output indices with bounded constant coefficient

Let \(D\) take the absolute differences of consecutive decimal digits, from left to right, and \(T_n=n(n+1)/2\). Fix an integer polynomial \(S\) of degree three with positive leading coefficient and \(S(0)\le 10{,}000{,}000\). There are only finitely many triangular inputs \(m\) with \(D(m)=T_{S(10^k)}\), \(k\ge0\), and \(S(10^k)\ge0\). The other three coefficients of \(S\) are unrestricted. A [subsequent exhaustive terminal-root bound](QUARTIC_ROOT_BOUND.md) increases the upper limit on \(S(0)\) to \(14{,}862{,}704\).

If \(S(0)<0\), the continuous polynomial \(S\) takes the value \(-1/2\) at some positive real number. There \(T_{S(X)}=-1/8\), so this output polynomial has a negative coefficient. The borrowed-block exclusion in the cited polynomial reduction proves finiteness. The computation below covers the remaining \(0\le S(0)\le10{,}000{,}000\).

The same conclusion holds for \(S\in\mathbb Z[1/10][X]\) of degree three with positive leading coefficient, counting only integer nonnegative output indices. For some fixed \(j\ge0\), all nonconstant coefficients of \(S(10^jX)\) are integers. An integral output index at any \(k\ge j\) then forces \(S(0)\) integral. The earlier finitely many exponents yield finitely many triangular inputs by the fixed-output case of the same polynomial reduction.

The prior polynomial-output reduction takes any infinite family to a normalized integral quartic \(R=r+4uX+4vX^2+4gX^4\), with \(r>0\) odd, and a cubic \(s_0+s_1X+s_2X^2+s_3X^3\). Parameter shifts \(X\mapsto10^jX\) fix \(s_0=S(0)\). The sign of \(R\) can be chosen independently since only its square is used. The surviving values of \(|4g|\) are 8, 400 and 8000. The two-direction terminal enumeration and decimal lifts exclude 8 and 400 throughout the stated interval. [Polynomial reduction](POLYNOMIAL_OUTPUT_DEGREES.md) · [Primitive quartic phases](CUBIC_LEADING_COEFFICIENT.md) · [Terminal enumeration and first two lifts](QUARTIC_TERMINAL_RANGE.md)

## Magnitude 8000

Write \(g=2000\epsilon\), \(u=10x\), \(v=100V\), \(s_1=10A\), \(s_2=20B\), \(s_3=400C\), and \(Y=2s_0+1\). Here \(B\) is odd, \(C,V\) are units modulo five, \(x,A,C\) have the same parity and \(V\) has the opposite parity. Groups 4, 5 and 1 respectively give \(5\mid r\iff5\mid B\iff5\mid x\) and \(5\mid rx\), hence \(5\mid r,B,x\). The third pair after stripping three decimal zeros is \((-4xV,2(AB+YC))\). Divisibility by five on the signed side implies \(5\mid YC\) on the unsigned side, whence \(5\mid Y\). [Parity and sixth-group deductions](CUBIC_LEADING_COEFFICIENT.md) · [First, fourth and fifth group deductions](CUBIC_ZERO_TERMINAL.md)

Put \(r=5\rho\), \(Y=5y\), \(x=5P\), \(B=5D_0\). Thus \(R=r+200PX+400VX^2+8000\epsilon X^4\). Substitution into the six signed/unsigned group identities gives the pairs below after stripping \(1,2,4,4,5,5\) zeros in order.

| Group | Signed value | Unsigned value |
| --- | --- | --- |
| 1 | \(-25\rho P\) | \(25yA\) |
| 2 | \(-5(10P^2+\rho V)\) | \(5(A^2+5yD_0)\) |
| 3 | \(-2PV\) | \(AD_0+yC\) |
| 4 | \(-(2V^2+\epsilon\rho)\) | \(5D_0^2+4AC\) |
| 5 | \(-4\epsilon P\) | \(4D_0C\) |
| 6 | \(-8\epsilon V\) | \(8C^2\) |

For each surviving terminal \((s_0,r,d)\) with \(5\mid r,Y\), \(d\) is the actual lower input digit of group one. Knowing the signed residue and \(d\) determines the unsigned suffix. The other five groups may use any respective boundary digit consistent with a common boundary profile. In particular, \(P,V\) run over all residues modulo nine such that \(r+200P+400V+8000\epsilon\equiv0\pmod3\), required by the input-index integrality. The beginning digit is \(r^2\bmod9\), where residue zero allows either 0 or 9. Since \(10\equiv1\bmod9\), adding each signed group yields the next boundary digit modulo nine, including when a common power of ten was stripped. All 27 profiles per sign end at the required digit 8. Choosing a profile independently of the lifted residues can only enlarge the set under examination.

The five unknown integer residues \(P,V,D_0,C,A\) lift by all digits from width \(j\) to width \(j+1\). Both signs are included. The fixed restrictions applied are \(D_0\) odd, \(5\nmid VC\), \(P\equiv A\equiv C\not\equiv V\bmod2\). No absolute sign or height is assumed in this lift. At each group the residue of the signed integer and a candidate lower digit give the unique unsigned suffix through successive signed jumps. Each tuple is discarded only if a necessary condition fails.

| \(s_0\) | \(r\) | Lower digit | Numbers of survivors at successive widths |
| ---: | ---: | ---: | --- |
| 2 | 15 | 0 | 124, 664, 24, 0 |
| 17 | 65 | 4 | 128, 908, 22, 0 |
| 6,682 | 37,615 | 7 | 146, 854, 44, 48, 0 |
| 57,497 | 189,985 | 7 | 130, 918, 60, 0 |

**Replay.** In this directory, run the terminal enumeration and pass its JSON to the final lift.

~~~sh
node quartic-terminal-range.cjs 10000000 > quartic-terminal-range-10000000.json
node quartic-phase-8000-terminal-lift.cjs quartic-terminal-range-10000000.json --cross-check
~~~

The archived JSON is the exact stdout from the V8 JavaScript executor running these standalone CommonJS sources with the indicated arguments and file contents. The commands above reproduce the calculation in Node. Both opposite terminal searches agree on all 25 phase-400 triples and all 15 triples having \(5\mid r\). The search reads 10,000,001 triangular words, of which 4,030,565 pass the digit-walk test. The last command checks the earlier empty lifts and emits all four sets of counts. In cross-check mode it enumerates unsigned digit walks from the most significant end for every queried digit mask. These masks agree exactly with those obtained from the signed residues at the least significant end. This is an ordinary computational proof conditional on the cited polynomial reduction. The argument supplies neither an effective last exponent for a given cubic nor a decision for the unrestricted A087597 problem. [Last-phase source](quartic-phase-8000-terminal-lift.cjs) · [Ten-million terminal receipt](quartic-terminal-range-10000000.json) · [Last-phase receipt](quartic-terminal-completion-10000000.json) · [Million-index control](quartic-terminal-completion-1000000.json) · [Opposite-walk control](quartic-terminal-completion-cross-1000000.json)
