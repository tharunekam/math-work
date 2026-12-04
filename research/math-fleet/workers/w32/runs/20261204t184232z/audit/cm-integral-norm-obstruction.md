# Integral CM norm values: the exact polarized class obstruction

Status: ordinary mathematical proof and primary-source audit. This note contains no Lean formalization and makes no asymptotic distribution claim.

## 1. Setting and the three different norm questions

Let K/F be a CM quadratic extension, let sigma be complex conjugation, and put d = [F:Q]. Write I_K for the group of nonzero fractional ideals, Cl_K for the ordinary ideal class group, Cl_F^+ for the narrow class group, E_K and E_F for the unit groups, and E_F^+ for the totally positive units. All norms below are relative norms from K to F. Let t be the number of finite primes of F ramified in K.

Fix a nonzero totally positive alpha in O_F. Distinguish:

1. The ideal (alpha) is the norm of an integral ideal of O_K.
2. The element alpha belongs to N(K^*).
3. The element alpha belongs to N(O_K \ {0}).

The third implies the other two. The first and second together need not imply the third. The finite obstruction below retains the exact integral split-prime allocations, rather than replacing them by their generated group.

For fractional ideals, the identity

\[
N(I)\,O_K=I\,\sigma(I)
\]

and injectivity of ideal extension from F to K identify N(I)=(alpha) with I sigma(I)=alpha O_K.

## 2. The standard group and its exact sequence

The appropriate standard object is the **Shimura class group**, also called a polarized ideal class group in this setting:

\[
\mathcal C_K=
\{(I,\alpha):I\in I_K,\ \alpha\in F_{>0}^{*},
                  \ I\sigma(I)=\alpha O_K\}
/
\{((x),Nx):x\in K^*\}.
\]

Multiplication is componentwise. This is the group in Dina–Ionica–Sijsling, Definition 2.1.1, equation (2.1.2). Their equation (2.1.3) gives the class/unit sequence, with the norm landing in the **narrow** class group:

\[
1\longrightarrow E_F^+/N E_K
 \longrightarrow \mathcal C_K
 \longrightarrow \mathrm{Cl}_K
 \xrightarrow{N^+}\mathrm{Cl}_F^+.
\]

Reference: [Dina–Ionica–Sijsling, arXiv:2104.04919v4, §2.1](https://arxiv.org/pdf/2104.04919).

Put S=ker(N^+). The exact short sequence relevant here is therefore

\[
1\longrightarrow U\longrightarrow\mathcal C_K
 \longrightarrow S\longrightarrow1,
 \qquad U=E_F^+/N E_K.
\tag{2.1}
\]

Here is a direct verification. The class of (I,alpha) maps to [I], whose narrow norm is trivial. Conversely, any class in S has a representative I with N(I)=(alpha) for some totally positive alpha. If I=(x), divide the pair by ((x),Nx); the remaining pair is (O_K,alpha/Nx), with alpha/Nx a totally positive unit. Such a unit pair is trivial precisely when that unit is the norm of a unit of O_K.

The map N^+ is not always onto. The failure at the right of the longer sequence must not be silently discarded.

For a fixed *principal* integral norm-lift ideal I=(x), the remaining obstruction is exactly

\[
[\alpha/Nx]\in E_F^+/N E_K.
\]

The use of U in (2.1) records this generator obstruction automatically.

## 3. Split-prime changes and the exact integral criterion

Define the homomorphism

\[
T:\mathrm{Cl}_K\longrightarrow\mathcal C_K,\qquad
T([J])=[(J/\sigma(J),1)].
\tag{3.1}
\]

It is well-defined: replacing J by (z)J changes the pair by the principal pair of z/sigma(z), whose norm is 1.

Suppose

\[
(\alpha)=\prod_{\mathfrak p}\mathfrak p^{n_{\mathfrak p}}.
\]

An integral ideal I with N(I)=(alpha) exists if and only if every inert prime has even n_p. Indeed:

- At an inert prime, the unique prime P over p has norm p^2, so its exponent in I must be n_p/2.
- At a ramified prime, the unique prime P over p has norm p, so its exponent is n_p.
- At a split prime p=P sigma(P), its contribution is
  P^{a_p} sigma(P)^{n_p-a_p}, with 0 <= a_p <= n_p.

Choose one prime P above every split prime dividing (alpha), and let I_0 be the integral lift using exponent zero at P and exponent n_p at sigma(P), together with the forced inert and ramified factors. Set c_alpha=[(I_0,alpha)]. Then every integral norm-lift ideal, and no other one, has the form

\[
I(\mathbf a)=I_0\prod_{\mathfrak p\ {\rm split}}
          (P/\sigma(P))^{a_{\mathfrak p}},
\qquad 0\le a_{\mathfrak p}\le n_{\mathfrak p}.
\]

Consequently the exact answer to the integral element problem is

\[
\boxed{
\alpha\in N(O_K\setminus\{0\})
\iff
1\in
c_\alpha
\left\{
\prod_{\mathfrak p\ {\rm split}}
       T([P])^{a_{\mathfrak p}}:
       0\le a_{\mathfrak p}\le n_{\mathfrak p}
\right\}.
}
\tag{3.2}
\]

Proof: a pair (I,alpha) is trivial precisely when I=(x) and Nx=alpha. When I is integral, xO_K subset O_K implies x in O_K. Conversely, any integral x gives exactly such a trivial pair.

Formula (3.2) is a finite subset-membership test in the finite group C_K. It incorporates both nonprincipal ideal classes and the norm-unit obstruction. The bounded product in braces is generally not a subgroup or a whole coset.

## 4. The positive norm-genus quotient

For clarity, define the following quotient explicitly; the name “positive norm-genus quotient” in this note refers to this definition:

\[
\mathcal G^+_{K/F}=\mathcal C_K/T(\mathrm{Cl}_K).
\tag{4.1}
\]

For c=[(I,alpha)],

\[
c^2=T([I]),
\]

because the quotient of the two displayed representatives is the principal pair ((alpha),alpha^2). Thus G^+ is an elementary abelian 2-group.

There is also an exact arithmetic interpretation. Put

\[
\mathcal A^+=
\{\alpha\in F_{>0}^*:(\alpha)\in N(I_K)\}.
\]

Then projection onto alpha induces

\[
\boxed{\mathcal G^+_{K/F}\simeq\mathcal A^+/N(K^*).}
\tag{4.2}
\]

Surjectivity follows from the definition of A^+. For the kernel, if alpha=Nx, then I/(x) is a norm-one fractional ideal. Such an ideal has exponent zero at inert and ramified primes, and opposite exponents at conjugate split primes; hence it is J/sigma(J) for a fractional ideal J. Therefore its pair lies in im T. The reverse inclusion is immediate.

In particular, the image of c_alpha in G^+ is independent of all lift choices and vanishes precisely when alpha is a **field** norm. Its vanishing is necessary for (3.2), but in general is not sufficient for that bounded integral test.

To relate this to the ordinary class-group genus construction, write

\[
H=(1-\sigma)\mathrm{Cl}_K
 =\{[J/\sigma(J)]:[J]\in\mathrm{Cl}_K\}\subseteq S,
\qquad E_N=E_F\cap N(K^*).
\]

All elements of E_N are totally positive. Projection of C_K onto S yields

\[
1\longrightarrow E_F^+/E_N
 \longrightarrow\mathcal G^+_{K/F}
 \longrightarrow S/H\longrightarrow1.
\tag{4.3}
\]

Indeed, the image of T in S is H. Its intersection with the unit kernel U is exactly E_N/N E_K: a unit u that is a global norm arises from a norm-one principal fractional ideal, which is J/sigma(J); conversely a unit pair in im T represents a global norm. Quotienting (2.1) therefore gives (4.3).

Thus the relevant class quotient is S/H together with the positive unit/global-norm quotient. The ordinary class-group genus quotient Cl_K/H has order |Am|: the endomorphism 1-sigma of the finite class group has kernel Am and image H. Using that full quotient alone retains base-field class information that is absent from a fixed positive principal norm.

## 5. Ambiguous classes and exact index calculations

Let Am=Cl_K^{<sigma>}. Let Am_st be its subgroup consisting of classes containing a sigma-invariant fractional ideal. These are the **strongly ambiguous** classes. They must not be confused with all invariant classes.

Hilbert 90 proves

\[
\boxed{\ker T=\mathrm{Am}_{st}.}
\tag{5.1}
\]

For if T([J])=1, then J/sigma(J)=(x) with Nx=1. Write x=y/sigma(y); then J/(y) is invariant. The converse follows by choosing an invariant representative.

The primary formulas needed are Lemmermeyer’s Theorem 1 and Proposition 1:

\[
|\mathrm{Am}|=
\frac{h_F\,2^{t+d-1}}{[E_F:E_N]},
\qquad
|\mathrm{Am}_{st}|=
\frac{h_F\,2^{t+d-1}}{[E_F:N E_K]},
\tag{5.2}
\]

and

\[
1\longrightarrow\mathrm{Am}_{st}
 \longrightarrow\mathrm{Am}
 \longrightarrow E_N/N E_K\longrightarrow1.
\tag{5.3}
\]

The d infinite places of F all ramify in the CM extension, explaining t+d in the ramification count.

Reference: [Lemmermeyer, The Ambiguous Class Number Formula Revisited, arXiv:1309.1071, Theorem 1 and Proposition 1](https://arxiv.org/pdf/1309.1071).

Write

\[
n=[\mathrm{Cl}_F^+:N^+(\mathrm{Cl}_K)],
\quad
u=[E_F^+:N E_K],
\quad
v=[E_F^+:E_N],
\quad
s=[E_F:E_F^+].
\]

The signature exact sequence gives h_F^+=h_F 2^d/s. Consequently (5.2) becomes

\[
|\mathrm{Am}_{st}|=\frac{h_F^+\,2^{t-1}}{u},
\qquad
|\mathrm{Am}|=\frac{h_F^+\,2^{t-1}}{v}.
\tag{5.4}
\]

Also |S|=h_K n/h_F^+, |C_K|=u|S|, and by (5.1),
|im T|=h_K/|Am_st|. Cancelling these factors gives

\[
\boxed{|\mathcal G^+_{K/F}|=n\,2^{t-1}.}
\tag{5.5}
\]

The occurrence of 2^{-1} when t=0 is intentional; n is then 2.

The narrow norm index is exactly

\[
n=
\begin{cases}
1,&t>0,\\
2,&t=0.
\end{cases}
\tag{5.6}
\]

A primary source states both parts explicitly: Andreatta–Goren–Howard–Madapusi Pera, equation (9.5.4) and its following paragraph, identifies the finite-unramified image as the kernel of the nontrivial quadratic character on Cl_F^+. In the ramified case the norm map is onto.

Reference: [Faltings Heights of Abelian Varieties with Complex Multiplication, p.127, equation (9.5.4)](https://www.math.mcgill.ca/goren/PAPERSpublic/Colmez_v3.5.pdf).

Thus the exact genus index is

\[
\boxed{
|\mathcal G^+_{K/F}|=
\begin{cases}
2^{t-1},&t\ge1,\\
1,&t=0.
\end{cases}}
\tag{5.7}
\]

In particular, the finite field-norm obstruction depends on the finite ramification count, not on a full class-number divisor. The exact associated identities are

\[
|S/H|=\frac{n\,2^{t-1}}{v},
\qquad
|\mathrm{Am}/\mathrm{Am}_{st}|=\frac{u}{v}.
\]

This also proves v divides |G^+|. The distinction between the narrow norm index and the genus index matters at t=0: the former is 2 and the latter is 1. Their algebraic ratio is

\[
\frac{n}{|\mathcal G^+_{K/F}|}=2^{1-t}
\]

in both cases. This identity alone is not a density statement.

## 6. Unit-index bounds and the size of the full obstruction group

Let mu_K be the roots of unity and let

\[
Q_K=[E_K:\mu_K E_F]\in\{1,2\}.
\]

Hasse’s unit-index equality gives

\[
Q_K=[N E_K:E_F^2].
\]

Both assertions appear in Lemmermeyer, Proposition 1(a).

Reference: [Ideal Class Groups of Cyclotomic Number Fields I, arXiv:1202.5777, Proposition 1(a)](https://arxiv.org/pdf/1202.5777).

The equality can also be checked directly: the norm induces an isomorphism
E_K/(mu_K E_F) -> N E_K/E_F^2. If the norm of a unit is the square of a unit of F, their quotient has norm 1; all of its conjugates have absolute value 1, so it is a root of unity.

Dirichlet’s unit theorem and the signature map now give

\[
u=\frac{[E_F^+:E_F^2]}{Q_K}
 =\frac{2^d}{sQ_K}
 =\frac{h_F^+}{h_F Q_K}
 \le2^{d-1}.
\tag{6.1}
\]

Here s>=2 since -1 is not totally positive. Combining this with (2.1) gives the exact full-group size

\[
|\mathcal C_K|
 =u\,\frac{h_Kn}{h_F^+}
 =\frac{n}{Q_K}\frac{h_K}{h_F},
\tag{6.2}
\]

and the safe bounds

\[
1\le u\le2^{d-1},\qquad
1\le v\le\min(2^{d-1},2^{\max(t-1,0)}),\qquad
|\mathcal C_K|\le2^{d-1}h_K.
\]

Even when G^+ is trivial, U may be nontrivial. For a totally positive unit alpha, the only integral norm-lift ideal is O_K, so the exact integral obstruction is its class in U. A field norm of a unit need not be the norm of a unit.

## 7. A deterministic sufficient condition for integral realization

The distinction between the finite subset in (3.2) and the subgroup im T can be expressed in a useful exact lemma.

Choose generators g_1,...,g_r of im T and let o_j be the order of g_j. Suppose the split primes dividing (alpha) contain mutually disjoint collections S_j. Orient a prime P over each p in S_j so that T([P])=g_j, and assume

\[
\sum_{\mathfrak p\in S_j} n_{\mathfrak p}\ge o_j-1
\qquad(1\le j\le r).
\tag{7.1}
\]

Then the bounded product in (3.2) contains all of im T. For each j, sums of the integer intervals [0,n_p] fill the interval
[0,sum n_p], which contains a complete set of residues modulo o_j. The collections are disjoint, so these choices are independent across generators.

Therefore, under (7.1),

\[
\alpha\in N(O_K\setminus\{0\})
\iff
\alpha\in N(K^*),
\]

provided the inert-parity condition holds. Equivalently, genus-zero plus (7.1) is sufficient.

A stronger but simpler hypothesis is at least o_j-1 distinct split primes for each generator, each occurring to positive valuation. If a prime lies above an ideal class C_j or sigma(C_j), conjugating the chosen prime reverses T(C_j), so orientations can be chosen consistently. Repeated conjugacy orbits can be merged; alternatively keep the explicit disjointness hypothesis.

There is a simultaneous generator consequence. The saturation condition depends only on the ideal (alpha), so it applies to every totally positive generator alpha epsilon with epsilon in E_F^+. If one such generator alpha is a field norm, then

\[
\{\epsilon\in E_F^+:\alpha\epsilon\in N(K^*)\}=E_N.
\]

Under saturation these are exactly the generators that are integral element norms. Modulo N E_K, they form a single coset of E_N/N E_K, of size u/v. Thus saturation removes any additional algebraic obstacle to realizing all the permitted unit cosets; a distribution statement about those cosets remains separate.

This is a deterministic algebraic saturation result. It supplies the exact interface for an analytic theorem about availability of split primes, but does not prove such availability or its frequency.

## 8. Explicit genus-zero failure of integral realization

Let

\[
K=\mathbb Q(\sqrt{-23}),\qquad
O_K=\mathbb Z[\omega],\qquad
\omega=(1+\sqrt{-23})/2.
\]

The prime 2 splits: the minimal polynomial X^2-X+6 has two distinct roots modulo 2. In particular (2,omega) is an integral ideal of norm 2.

Also

\[
N((1+\omega)/2)=N((3+\sqrt{-23})/4)=2,
\]

so 2 is a field norm. Nevertheless,

\[
N(x+y\omega)=x^2+xy+6y^2
=(x+y/2)^2+(23/4)y^2
\]

cannot equal 2 for integers x,y. If y is nonzero, the final term alone exceeds 2; if y=0, one would need x^2=2.

There is only one finite ramified prime, 23, so (5.7) gives |G^+|=1. This example exhibits an integral ideal norm and a vanishing genus obstruction without an integral element norm. No class-number computation is needed.

## Scope of the conclusion

The exact algebraic answer is the bounded subset criterion (3.2) in the Shimura class group. Its quotient G^+ detects the field-norm obstruction and has the exact order (5.7). The group sizes, unit factors, ambiguous-class factors, and deterministic saturation criterion above are rigorous.

No statement here asserts equidistribution among these classes, an asymptotic count of norm values, a uniform error term as K varies, or a leading constant obtained by dividing by h_K or |C_K|. Those are separate analytic questions.
