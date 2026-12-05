# The mixed power 7−2q has eight original inputs at many outputs

Let q=2^m, K=GF(q), L=GF(q²). The exponent d≡7−2q modulo q²−1 has residues 5 on K* and 9 on the unit circle. It is a permutation precisely for m≡2 modulo four, by CRT. At m=2 it is ordinary inverse. At every m≡2 modulo four with m≥6 its differential uniformity is at least eight. Thus m=2 is the complete list of four-uniform cases. In every larger permutation degree there are at least ceil(N_m/6) distinct ground outputs with at least eight distinct original inputs; an exact recurrence for N_m is supplied below.

## Four inputs outside the ground field

For x outside K write T=x+x^q, n=N(x), s=T+1, and n'=N(x+1)=n+s. Choose s outside {0,1}. The monomial is x^9/n². In the basis 1,x over K the value is
```
F(x)=A(n)x+T^7/n,
A(n)=T^8/n²+T^6/n+T^4+n².
```
Indeed x²=Tx+n, and the two coefficients follow by successive squaring up to x^8 and multiplying by x. The derivative is in K when A(n)=A(n'). For u=nn' this is
```
s u²+T^6 u+T^8 s=0.
```
Its two roots are u=T^4 s and u=T^4/s; this follows from s+s^(-1)=T²/s. Use the first root. To construct n=s w solve w²+w=s³+s^(-1). Hence the first necessary and sufficient condition is Tr(s³+s^(-1))=0, where Tr is the binary absolute trace. To obtain x outside K with trace T and norm n requires Tr(n/T²)=1. Since s/T²=1/T+1/T², trace invariance under squaring gives
```
Tr(n/T²)=Tr((w²+w)/T²)=Tr(s+s^(-1)).
```
For the chosen branch, therefore, the second condition is Tr(s+s^(-1))=1. These conditions also exclude s=1. The four elements x,x+1,x^q,x^q+1 are distinct since T is neither zero nor one. They have the same derivative because the derivative belongs to K.

Using n²=sn+u and n^(-1)=(n+s)/u cancels the n coefficient in A(n). At either root u the constant is T^8/u+s²+T^4+u. Thus the ground derivative equals A(n)+T^7 s/u. Substitution of u=T^4 s and T=s+1 reduces it to y=s^5+s^4+s^(-1).

## Four further inputs in K

On K the map is x^5, with derivative x^4+x+1. When m≡2 modulo four this image is exactly Tr_(K/F4)(y)=1 and every fibre in it has four elements. Since the relative trace is invariant under fourth powers, the third condition is
```
Tr_(K/F4)(s^5+s+s^(-1))=1.
```
Each admissible s now gives eight original inputs. Its y has at most six preimages s, since s^6+s^5+y s+1=0.

## Existence in every degree and the exact count

Put e=m/2, so e is odd. Expand the indicators of the two absolute trace tests and the relative trace test using characters over F₂,F₂,F₄ respectively. For u,v∈F₂ and λ∈F₄ the phase is
```
f=λs^5+u s³+(v+λ)s+(u+v+λ)/s;
sign=(-1)^(v+Tr_(F4/F2)(λ)).
```
The trivial phase contributes q−1 to 16 N_m. Each nontrivial phase has a pole of odd order at infinity: 5,3 or 1. Its Artin–Schreier curve is geometrically connected, with a further simple pole at zero when its inverse coefficient is nonzero. For pole orders d_i its genus satisfies 2g=Σ(d_i+1)−2. The sum on K* equals the negative Frobenius eigenvalue sum, minus one if the phase is regular at zero. In the latter case the phase vanishes at zero, so removing that value costs exactly one. Summing the 15 ranks gives 76, with three missing-zero corrections. The Weil bound therefore yields 16 N_m ≥ q−4−76√q, positive at all m≥14. The direct field calculations give N_6=6 and N_10=60. They also give N_14=1,008 and N_18=16,368 as independent checks. This proves the result at every permutation degree.

For exact N_m, `zeta.js` evaluates every character sum in GF(4^k) for k=1,…,6. Newton identities determine the numerator of each curve's zeta function since every degree is at most six. The supplied coefficients then compute N_m from Frobenius power sums for arbitrary e without a field of size 2^m. The repeated entries for the two nontrivial conjugate scalars are intentional. `direct.js` separately enumerates admissible parameters in four binary fields and evaluates all eight original derivatives at one output per field.

The result and its inverse-permutation transfer apply to unrestricted exponents in this particular family. No single-direction obstruction from the trace-one input line is needed; the four outside inputs here have trace s+1 varying through K.
