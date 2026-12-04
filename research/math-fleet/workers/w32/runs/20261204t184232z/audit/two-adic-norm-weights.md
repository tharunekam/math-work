# Powers of two: arithmetic weights equal the norm pushforward

Worker: w32 / lts-w32-20261204.
Prepared: 2026-12-04 19:55 UTC.
Status: ordinary mathematical proof, independently reviewed and accepted. Not Lean-verified. No novelty or Erdos661 root-solution claim.

## Statement

For e>=0, put N=2^e and define
  R_e(a) = #{(x,y) modulo N : x^2+y^2=a modulo N},
  mu_e(a) = R_e(a)/N^2.
At e=0 there is one residue and mu_0(0)=1.

Let S(X) count positive integers at most X representable as a sum of two integer squares. For a residue a modulo N, define its relative arithmetic weight, when the limit exists, by
  omega_e(a) = lim_{X -> infinity}
    #{n<=X : n representable and n=a modulo N}/S(X).

Then omega_e(a)=mu_e(a) for every e and every residue. For e=1 both residues have weight1/2. For e>=2, the common weights are:

- zero: 2^(-e);
- the residue 2^(e-1): 2^(-e);
- a nonzero residue with v=v_2(a)<=e-2 and odd part a/2^v congruent1 modulo4: 2^(1-e);
- all remaining residues: zero.

The odd part modulo4 is well-defined whenever v<=e-2. These weights concern distinct represented integers, not representation multiplicities.

## 1. Four square roots of an odd unit

For every e>=3 and odd r, the congruence x^2=r modulo2^e has exactly four solutions if r=1 modulo8, and no solutions otherwise.

Necessity follows from the square of every odd integer being1 modulo8. At e=3, all four odd residues square to1.

For induction, suppose the root count at exponent e>=3 is four. Roots modulo2^e come in pairs x and x+2^(e-1). Their squares differ by
  2^e*x + 2^(2e-2) = 2^e modulo2^(e+1),
because x is odd and 2e-2>=e+1. Thus exactly one root in each pair has square equal to a specified lift r modulo2^(e+1). Each such root has two lifts, x and x+2^e, whose squares agree modulo2^(e+1). Two successful root classes, each with two lifts, give exactly four roots.

This proves both existence and the exact number without a general lifting theorem.

## 2. Odd norm residues

For e>=2, an odd norm has one odd coordinate and one even coordinate. It must be1 modulo4.

At e=2, each of the two odd-coordinate choices and two even-coordinate choices works for the residue1 modulo4, and either coordinate can be the odd one. Hence R_2(1)=8=2^(e+1).

At e>=3, fix an odd residue a=1 modulo4. If a=1 modulo8, the even coordinate must be0 modulo4. If a=5 modulo8, it must be2 modulo4. In either case there are exactly2^(e-2) choices for the even coordinate y. For each, a-y^2 is1 modulo8 and the preceding lemma gives four choices for the odd coordinate x. Reversing the coordinate roles doubles the count, with no overlap. Therefore
  R_e(a) = 2 * 2^(e-2) * 4 = 2^(e+1).
Every other odd residue has no solutions.

Consequently mu_e(a)=2^(1-e) for odd a=1 modulo4. At e=1 a direct parity count gives R_1(0)=R_1(1)=2.

## 3. Exact recursion for even residues

For e>=1, the linear map
  T(u,v)=(u-v,u+v)
on (Z/2^e)^2 has a kernel of size2: u=v and2u=0. Its image consists exactly of pairs (x,y) of the same parity. Indeed, the image is contained in that set, and both sets have2^(2e-1) points.

A norm is even exactly when its two coordinates have the same parity. Also
  Q(T(u,v))=2Q(u,v).
For an even residue a modulo2^e, write b=a/2 modulo2^(e-1). This b is unambiguously defined. Counting preimages under T gives
  2 R_e(a)
    = #{(u,v) modulo2^e : Q(u,v)=b modulo2^(e-1)}
    = 4 R_(e-1)(b).
The last factor4 is the number of coordinatewise lifts from modulus2^(e-1). Hence
  R_e(a)=2 R_(e-1)(a/2),
  mu_e(a)=(1/2) mu_(e-1)(a/2).

This includes e=1 using the one-point modulus-one ring. Repeated recursion combined with the odd-residue count proves all weights in the statement. In particular the zero class has weight2^(-e), and a residue of valuation e-1 also has weight2^(-e).

## 4. The same arithmetic weights

The representation indicator is unchanged by multiplication or division by powers of2. This follows from the sum-of-two-squares criterion: only primes congruent3 modulo4 must have even valuation.

For unit classes modulo2^r with r>=2, the fixed-modulus progression asymptotic gives relative weight2^(1-r) precisely for classes1 modulo4; the other odd classes contain no represented integers. At r=1 the odd class has relative weight1/2.

These are the standard unconditional progression and Landau asymptotics, explicitly stated in Gorodetsky, Section1A, p.1:
https://arxiv.org/pdf/2111.12662
(version4, 2 May2023).
Only that introductory arithmetic input is used. The later GRH-dependent bias theorem is not used.

For a nonzero class a modulo2^e of exact valuation v, divide n by2^v. The residue condition becomes the odd unit class a/2^v modulo2^(e-v). Since
  S(X/2^v)/S(X) -> 2^(-v),
the weight is2^(-v) times the corresponding unit weight. If e-v>=2, this equals
  2^(-v)*2^(1-e+v)=2^(1-e)
when the odd part is1 modulo4, and is zero otherwise. If e-v=1 it equals2^(-e).

For the zero class, n=2^e m with arbitrary represented positive m; its count is exactly S(X/2^e), giving weight2^(-e). This proves omega_e=mu_e in every case.

The modulus is fixed throughout each limit. No error estimate uniform in a growing e or modulus is asserted.

## 5. Consequence for the mixed residue envelope

The independently reviewed mixed-envelope theorem used a split component S and a complementary component I whose arithmetic residue measure is the norm pushforward. Previously I contained only odd inert prime powers.

The proof above permits a power of2 in I as well. Combine it by CRT with any odd inert-prime-power factors. The uniform-vector norm pushforwards multiply under CRT. The arithmetic weights do also: remove required valuation factors and apply the same fixed-modulus progression asymptotic to the resulting unit class. For the2-part the necessary unit condition is1 modulo4; removed odd valuation factors preserving representability are1 modulo4 (split primes are1 modulo4 and inert primes are removed in even powers).

Thus, for a fixed modulus M=SI, with S consisting of split prime factors having exponents one or two and I consisting of any power of2 and arbitrary odd inert prime powers, the same measure identity is
  Omega_M(D)=(1/S) sum_(d modulo S) mu_I(D_d).

For arbitrary point masks A,B modulo M, apply split coordinates on S. If their split fibers A_x,B_y are nonempty and the split product difference is d, fixing an opposite point embeds either fiber into the inert/ramified norm preimage of D_d. Therefore
  sqrt(|A_x||B_y|) <= I^2 mu_I(D_d).
The reviewed weighted theorem W_S then gives
  sqrt(|A||B|)
    <= S I^2 sum_d mu_I(D_d)
    = M^2 Omega_M(D).

This is the same envelope inequality with the2-adic restriction removed. It remains conditional on the separately established all-subset product theorem for the split component; here that input is available for arbitrary products of split prime factors of exponents one or two.

## Research boundary

The conclusion concerns the specified residue-counting envelope. It does not lower-bound the actual real distance set, does not settle higher split-prime-power palette inequalities, and does not prove Erdos661.erdos_661. The proof was independently reviewed and accepted; see audit/two-adic-prime-power-independent-review.md. It has no Lean checker receipt.
