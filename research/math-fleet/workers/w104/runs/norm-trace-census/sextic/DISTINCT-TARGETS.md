# Distinct original derivative targets and a uniform eight-input bound

Use the two sextic exponents, fields, and trace-compatible irreducible parameter set of ALL-SEXTIC.md and EXACT-PARAMETERS.md. Write I_g for the exact number of parameters in GF(2^g). Both exponents have at least 2I_g distinct derivative targets with six or more original inputs. At every g≥7 either exponent has uniformity at least eight. The conclusion also holds at g=3 and 5. In dimension 96 this construction gives **21,120 distinct targets with at least six inputs**, including **10,720 distinct targets with at least eight inputs**, for each exponent.

## Trace and norm of an original output

Write δ=s+1 and P=s²+s+1. For a contributing parameter the common denominator of the squared derivative satisfies
```
D(n)=δ³+δ S+N(a)N(a+s)=δ¹¹/P⁴,
S=s⁴δ²/P²,   N(a)=s³δ/P²,   N(a+s)=s³+s³/P+s³δ/P².
```
The first equality follows from n²+δn+δ²+S=0 and the cubic norm polynomial. For the squared derivative Y, the explicit formula is
```
Y=[sδ z+s n+δ]/D(n).
```
The trace in the quadratic extension E/k is s²δ/D(n). For its relative norm divided by the squared trace, write Y/Tr(Y)=z/s+n/(sδ)+1/s² and use z²+s z+n=0 and the equation for n. This gives 1/s⁴+s²/P². Taking square roots, the two original outputs y and its conjugate have elementary data
```
T(s)=Tr(y)=sP²/δ⁵,       R(s)=N(y)/Tr(y)²=δ³/(s² P).
```
They are distinct because T(s) is nonzero. With u=s/(s+1), this trace is the degree-five Dickson polynomial u⁵+u³+u. The outputs are the two roots of X²+T(s)X+T(s)²R(s). Both exponents supply six inputs for both outputs, even when the cyclic cubic construction initially chooses the other orientation. Indeed its six-input partner fibre for the inverse exponent has normalized target y^(−d⁻¹); the restriction of d⁻¹ to E is −Q modulo Q²−1, where Q=2^g. Thus this target is the conjugate y^Q. Conjugation already supplies both roots.

## Different admissible parameters have disjoint output pairs

Cross-multiply T(s)=T(t) and R(s)=R(t) and remove the diagonal factor s+t from each numerator. Their resultant in t, computed exactly over GF(2), is
```
s²(s+1)⁸(s²+s+1)³(s⁸+s⁷+s⁵+s⁴+1).
```
The exact seven-by-seven Sylvester determinant in target-audit.js uses polynomial multiplication over GF(2) and a subset expansion of the determinant. The first three factors are excluded parameters. The final factor is an irreducible octic. Its eight roots, in the polynomial basis defined by 0x11d in GF(256), are 55,103,114,124,160,167,172,244. At each its trace of h=1/s+s/P is zero in that field. Such a root only occurs in fields of degree divisible by eight, and its absolute trace of h stays zero in every extension. It cannot be admissible. Thus (T,R) separates all the admissible parameters over all finite binary fields. This proves the exact tally of distinct pairs from the construction.

## When two original quadratic-field inputs join the six

On E the exponent is −Q, so at a nonground target y the derivative has two inputs in E if and only if the absolute binary trace of 1/y is zero. This trace equals the trace over k of T/N(y)=1/(TR)=sδ²/P=s+1+f. The parameter condition already forces Tr(f)=0. Consequently the two additional inputs exist precisely when Tr_k(s+1)=0. They lie in E, whereas all six conjugate inputs constructed for the initial exponent are outside E. The inverse-permutation transport preserves this separation because both exponentiation and multiplication by a nonzero element of E preserve membership in E. There are exactly 5,360 such parameters in GF(65536), as checked by enumerating every s and testing the cubic and all three traces. The file degree96-eight.json independently gives eight actual binary-field inputs for each exact power.

For the all-degree bound, add the third trace test Tr(ℓ)=0, with ℓ=s+1. On the parameter line the seven nonconstant character sums from (1+χ(f))(1−χ(h))(1+χ(ℓ)) have genera 1,2,2,0,2,3,3 in the order f,h,f+h,ℓ,f+ℓ,h+ℓ,f+h+ℓ. On the cyclic cubic the respective genera are 3,6,6,2,6,9,9: ℓ adds a simple pole at each of the three geometric points over infinity. All these nonconstant covers are geometrically connected by their genuine odd poles. If H' counts the three tests on the parameter line and J' on its cubic, I'=H'−J'/3 counts the admissible irreducible parameters with eight inputs. Hasse–Weil and the same five and eleven omitted geometric points give
```
8H' ≥ Q+1−40−26√Q,     8J' ≤ Q+1+77+82√Q,
24I' ≥ 2Q−195−160√Q.
```
This is positive for Q≥8192. The explicit parameter counts at g=5,7,8,9,10,11,12 are 5,14,24,45,90,165,336, respectively. The direct exact degree-18 maximum is ten. The complete direct dimension-12 calculation gives maximum six for both powers.

    node target-audit.js
    python3 verify_binary.py degree96-eight.json
