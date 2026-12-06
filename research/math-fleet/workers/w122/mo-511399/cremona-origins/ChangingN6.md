# All positive inputs on the sixth varying-parameter curve

For \((a,b,c)=(1,431,2656355669720680)\), exactly four positive integers \(x\) make \((1+x)(1+bx)(1+cx)\) a square.

| Input \(x\) | Positive square root |
|---:|---:|
| 288 | 5,238,716,607,361 |
| 360 | 7,318,789,364,161 |
| 1289 | 49,537,023,793,020 |
| 6,163,238,212,808 | 16,371,752,770,431,681,723,758,469,441 |

The four inputs are the marks of the [varying family](../b18-unit/ChangingFamily.md). This certificate excludes every other input at every height.

## Three unit obstructions

The usual local tests on \(1+a_i x=d_i y_i^2\) leave 32 square classes. Testing modulo \(79\), a divisor of \(c\), leaves 16. On three of them \(K=(b-1)/2=215\) divides \(d_1\) and is coprime to \(D=bd_3\). As in the [fifth specialization](ChangingN5.md), a solution would give an integral unit of norm one with constant coefficient \((431x+216)/215\). At the three primes \(431,2054412737603,7\), each class requires the sign vector \((-,-,+)\).

| \(d_3\) | Convergents in the unit relation | Largest convergent index | Signs of the verified unit |
|---:|---:|---:|---|
| 108890208847429030049 | 33 | 7272 | \(+,-,+\) |
| 136112541750726548441 | 32 | 10276 | \(-,+,-\) |
| 16895513694975935731432889 | 37 | 248806 | \(+,-,+\) |

The [ramified-unit argument](RamifiedUnitSieve.md) excludes the required sign vector in each row. The present relations also use convergents \(A/C\) of \(\sqrt D/B\), where \(B\) is a positive divisor of \(D\). Start the complete quotients at \(p_0=0,q_0=B\). For the convergent through the \(j\)-th step,
\[
 (BA)^2-D C^2=(-1)^j Bq_j,\qquad BA=p_j C+q_j C_{\rm prev}.
\]
In the proof of integrality, \(\gcd(BA,C)\) can have prime factors only in \(B\). At a ramified prime, cancellation of a common factor subtracts an even number from the norm valuation and leaves the local sign unchanged. The odd ramified sign is therefore determined by the parity of \(v_p(Bq_j)\). These three radicands are \(3\bmod4\). At 2, a primitive pair with even norm has both coordinates odd and its norm is \(2\bmod4\); the two numerators of the quotient by its conjugate are even, giving 2-integrality. The [verifier](ramified-unit-exclusion.mjs) recomputes all continued quotients, prime factorizations and signed balances.

## Remaining classes and height bound

On the four classes with \(d_1=(c-1)/b\), take \(D=bc d_1=c(c-1),\ U=2bcx+b+c,\ K=c-b\). Elsewhere use \(D=bd_3,\ U=431x+216,\ K=215\). The thirteen remaining classes give 71 generalized Pell sequences. One positive-unit period of 31,012,814 is replayed by the [continued-fraction verifier](norm-seed-residues.mjs); all nine sequences on that field are eliminated in the base sieve.

With \(P=bc,\ S=b+c+bc,\ X=9Px+3S,\ Y=27Py\), write \(Y^2=X^3+AX+B\). The replay checks \(0<-4A^3-27B^2<7\cdot10^{108}\) and \(|A|<10^{38}\). Consequently \(c_1<10^{65},\ c_2<10^{82}\) in [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2). Its bound \(5\cdot10^{64}c_1\log(c_1)(c_1+\log c_2)<10^{199}\) and \(2U<X\) bound the nonnegative Pell indices by \(10^{199}\).

The initial modulus 720720 eliminates 63 of the 71 sequences. On each survivor 93 lifts preserve its signed representatives among \(0,\pm1\). The 5,624 prime tests lead to a 207-digit modulus. Direct reconstruction gives the four positive rows above and the control \(x=0,y=1\).

~~~sh
node complete-changing-n6.mjs
~~~

[Full certificate](changing-n6-certificate.json) · [Shared verifier](changing-fiber-verify.mjs)
