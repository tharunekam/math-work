# The five-adic valuations of all three cubic coefficients

Write \(S(X)=a_0+a_1X+a_2X^2+a_3X^3\in\mathbb Z[X]\), with \(a_3>0\), and \(T_n=n(n+1)/2\). If infinitely many triangular inputs \(m\) satisfy \(D(m)=T_{S(10^k)}\) at nonnegative integral indices, then \(a_1,a_2>0\). Let \(v_5\) be the exponent of five in a nonzero integer and write \(v_5(a_3)=3q+j\) with \(j\in\{0,1,2\}\). The following conditions are necessary for an infinite family.

| \(j\) | Normalized \(\lvert r_4\rvert\) | \(v_5(a_1)\) | \(v_5(a_2)\) |
| ---: | ---: | ---: | ---: |
| 0 | 8 | \(\ge q\) | \(=2q\) |
| 1 | 400 | \(=q\) | \(\ge2q+1\) |
| 2 | 8000 | \(\ge q+1\) | \(\ge2q+2\) |

Consequently failure of either entry in the applicable row proves finiteness for every constant \(a_0\). For example \(v_5(a_3)>3v_5(a_1)+1\) suffices for finiteness. When \(v_5(a_3)\equiv1\bmod3\), the stronger equality \(v_5(a_3)=3v_5(a_1)+1\) is necessary for an infinite family.

The constant refines the table. In row \(j=0\), \(v_5(a_1)=q\) when \(a_0\not\equiv2\bmod5\), and \(v_5(a_1)\ge q+1\) when \(a_0\equiv2\bmod5\). In row \(j=1\), \(v_5(a_2)=2q+1\) when \(a_0\not\equiv2\bmod5\), and \(v_5(a_2)\ge2q+2\) when \(a_0\equiv2\bmod5\). In row \(j=2\), an infinite family requires \(5\mid2a_0+1\), and \(v_5(a_2)=2q+2\) if \(25\nmid2a_0+1\).

## Normalization and proof

The polynomial reduction gives the positive linear and quadratic coefficients and the three residual leading magnitudes. Its integral normalization multiplies the original \(a_i\) by \(10^{hi}\) for one integer \(h\), possibly negative, yielding normalized coefficients \(s_i\) for \(i=1,2,3\). The three phases have \(v_5(s_3)=0,1,2\) respectively, so \(v_5(s_3)=j\) and \(h=-q\). It remains to check the normalized linear and quadratic valuations. [Polynomial reduction and primitive phases](CUBIC_LEADING_COEFFICIENT.md)

* **Magnitude 8.** Write \(s_1=A,\ s_2=2B,\ s_3=4C,\ u=5U\), with \(U\) odd and \(C\) a five-adic unit. After one common decimal zero is removed, the fifth signed/unsigned pair is \((-4\epsilon U,8BC)\). Divisibility by five transfers in either direction, so \(5\mid U\) exactly when \(5\mid B\). If both were divisible by five, the even signed and unsigned entries would have another common trailing zero. After removing it the pair would be \((-2\epsilon(U/5),4(B/5)C)\). The signed value is two modulo four, while the unsigned value vanishes modulo four. This contradicts their required equality up to sign modulo twenty. Hence \(v_5(s_2)=0\), and integrality gives \(v_5(s_1)\ge0\). The third reduced pair \((-10Uz,2(AB+YC))\) yields \(AB+YC\equiv0\bmod5\). Both \(B\) and \(C\) are units, so \(5\mid s_1\) precisely when \(5\mid Y=2a_0+1\). [Magnitude-8 normalized digit calculation](QUARTIC_TERMINAL_RANGE.md)

* **Magnitude 400.** Write \(s_1=2A,\ s_2=10B,\ s_3=40C,\ v=10z\), with \(5\nmid z\). The second pair after one decimal zero is \((-(20U^2+rz),2A^2+5YB)\), with \(Y=2s_0+1\). If \(5\mid A\), this pair implies \(5\mid r\). The fourth pair after two decimal zeros is \((-(2z^2+\epsilon r),5B^2+8AC)\). Its signed value would be a unit at five and its unsigned value divisible by five, a contradiction. Thus \(v_5(s_1)=0\) and \(v_5(s_2)\ge1\). The same second pair with \(A\) a unit forces \(5\nmid r\). Group 1 compares \(-rU\) with \(YA\), and group 5 compares \(-4\epsilon U\) with \(4BC\), where \(C\) is a unit. Therefore \(5\mid Y\) is equivalent to \(5\mid U\) and to \(5\mid B\). [Magnitude-400 coefficient deductions](QUARTIC_PHASE_400_BOUNDS.md)

* **Magnitude 8000.** Write \(s_1=10A,\ s_2=20B,\ s_3=400C,\ u=10x\), with \(5\nmid C\). The fourth, fifth and first reduced groups give \(5\mid r\Longleftrightarrow5\mid B\Longleftrightarrow5\mid x\) and \(5\mid rx\). Therefore all three are divisible by five. This uses the same calculation for every constant \(s_0\). It gives \(v_5(s_1)\ge1\) and \(v_5(s_2)\ge2\). Since \(5\mid x,B\) and \(5\nmid C\), the third pair \((-4xV,2(AB+YC))\) also gives \(5\mid Y=2a_0+1\). Put \(B=5D_0,\ x=5P,\ Y=5y\). After the further common decimal zeros, groups 5 and 3 compare \(-4\epsilon P\) with \(4D_0C\), and \(-2PV\) with \(AD_0+yC\). If \(5\mid D_0\), group 5 forces \(5\mid P\), and group 3 forces \(5\mid y\). Thus \(25\nmid Y\) gives \(5\nmid D_0\) and \(v_5(s_2)=v_5(100D_0)=2\). [Magnitude-8000 divisibilities](CUBIC_ZERO_TERMINAL.md) · [Further reduced groups](CUBIC_TERMINAL_BOUND.md)

Since \(v_5(a_i)=v_5(s_i)+iq\), these phase statements give the table. This ordinary proof uses the cited polynomial reduction and imposes no size bound on any coefficient.
