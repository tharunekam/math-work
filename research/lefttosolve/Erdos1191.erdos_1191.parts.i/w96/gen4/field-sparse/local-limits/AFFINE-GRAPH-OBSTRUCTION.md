# Four nearby marks obstruct a single affine exponential graph

On December 5, 2026, two independent integer checks established that the
H15 prime p=33287 admits no purely regular affine-graph witness even through
horizon 2 at coefficient 5. The three exact rank requirements are two marks
through 5, three through 40, and five through 240, with the endpoints
included. This applies to all choices of graph parameters and integer lifts.
The H15 witness's full Python verification, including its exceptional marks,
is a separate result. [H15 parameters and exhaustive checks](../README.md)

## Normalizing the field equation

The affine exponential graph used in the packet decodes an integer mark x
as d=v(x+t), where v is a unit modulo p(p−1). Its equation is
d≡g^d mod p, with g a primitive root. Select any occupied anchor x₀.
The graph equation at x₀ has the nonzero field value C=g^{v(x₀+t)}.
At an integer offset n≥0 it becomes

    Gⁿ = 1+s n in F_p,   G=gᵛ,   s=v/C.

Both G and s are nonzero. This equality is necessary for every regular
mark; discarding the primitivity and lift-injectivity requirements only
enlarges the search for small windows. Translating the least mark to
zero preserves the original upper rank bounds. Ruzsa's construction
provides the underlying field graph. [Ruzsa, §4](https://doi.org/10.4064/aa-65-3-259-282)

## Exact check at the H15 prime

At p=33287 the numbers of distinct pairs (G,s) passing the successive
tests are 166417, 181 and 0. Among the 181 lines passing the first two
tests, the largest number of occupied offsets through 240 is four.
For instance G=25167 and s=20981 have offsets 0,4,31,142 in that interval.

* `check_graph_prefix.py` tries every nonzero field element G. For each
  1≤n≤240, the unique possible slope is (Gⁿ−1)/n, since p>240. Grouping
  equal nonzero slopes counts lines, beginning with slopes occurring
  at least once among n=1,…,5.
* `check_graph_polynomials.py` instead reconstructs the possible bases
  from two positive anchors d<n. It intersects
  d(Tⁿ−1)−n(Tᵈ−1) with T^(p−1)−1 by polynomial gcd in F_p, factors
  the resulting squarefree polynomial into linear factors, discards
  zero slopes, and tests the recovered lines directly. The independent
  first count assigns each line to its least positive anchor d and counts
  excluded bases by polynomial gcd. It uses SymPy 1.14.0.

Neither algorithm uses the H15 witness's chosen multiplier, generator,
rotation or exceptional table. The counts establish that at least one
regularity exception, or a different construction, is needed at this
prime and coefficient. They do not determine the minimum number of
exceptions in the full H15 witness.

## The sharp horizon-2 coefficients at p=33287

The least integer coefficient is 14 for the enlarged normalized-line
class and **17 for a genuine regular unit-affine Ruzsa graph**. Both
programs accept `--sharp` to replay the lower bounds at the immediately
preceding coefficients. The rank tests increase monotonically in D.

| Class and coefficient tested | Nonzero parameter pairs passing the first two ranks | Pairs also passing the third |
| --- | ---: | ---: |
| All nonzero bases and slopes, D=13 | 1,256 | 0 |
| Primitive bases and nonzero slopes, D=16 | 842 | 0 |

At D=14 the line G=32526, s=15531 contains the five offsets
0,7,98,584,627. For the actual Ruzsa class take g=5, G=30034=5^10437,
s=30033. The five offsets 0,1,100,105,776 meet D=17. To certify that
this is an actual regular graph, the direct program verifies that g
generates the nonzero field, gcd(10437,p−1)=1, and the inverse
multiplier v=455729063 is a unit modulo p(p−1). The rotation is
t=803923472. Each offset has its own nonzero label, and the decoded
values d=v(x+t) satisfy d≡5^d mod p. The program checks all 15
unordered sums as well. This optimality is for horizon 2 at the
specified H15 prime; it makes no assertion of H15 feasibility at D=17.

For one arithmetic check of the following resultant mechanism, the
four earlier offsets 0,4,31,142 have residual polynomial degrees 29
and 138. Their 223-digit integer resultant is zero modulo 33287 and
is 229846735 modulo 33287², so its 33287-adic valuation is exactly one.

## The sharp coefficient-one horizon across all primes

The largest attainable horizon with coefficient one on a single unit-affine
Ruzsa component is **5**. The bounds at zero-based indices 1, 2
and 4 are 1, 8 and 48. The component selects at most
one integer lift of each field label, as in the regular packet.

The first two marks must be 0 and 1, hence s=G−1≠0. Let m be the third
mark and n<t the next two marks. Put
Pᵢ(T)=(Tⁱ−iT+i−1)/(T−1)², a monic polynomial with ascending coefficients
i−1,i−2,…,1. All of Pₘ(G), Pₙ(G), Pₜ(G) vanish modulo p. In particular
m≠2 since P₂=1. Thus 3≤m≤8 and m<n<t≤48, and p divides

    gcd(|Res(Pₘ,Pₙ)|, |Res(Pₘ,Pₜ)|).

The integer computation gives 255 nonzero resultants and 5,300 gcds.
Their prime divisors form a set of 27 primes with maximum 809. For
each candidate p, enumerate primitive G modulo p. For each exponent
0≤a<p−1, the unique least nonnegative candidate has x≡a mod (p−1)
and x≡(Gᵃ−1)/(G−1) mod p. These representatives lie in [0,p(p−1)).
They have distinct field labels. Any other nonnegative lift of the
same label adds a nonnegative multiple of the period, so the least
representatives maximize the count at every upper bound simultaneously.

The numbers of normalized pairs (p,G) passing every rank through levels
2, 3, 4, 5 and 6 are respectively 18, 11, 5, 1 and 0. The level-five
pair is (37,35). At ranks 1,2,4,8,16,32 its least representatives are
1,3,43,198,417,1132. The inverse multiplier 145 is a unit modulo 1332
and the rotation 900 realizes this normalized line on the original
graph with generator 35. Its 36 marks have 666 different unordered
sums. Consequently every coefficient-one prefix of horizon at least
six requires a mark outside any one such regular component. The H10
packet uses 34 exceptions to its chosen component.

`check_coefficient_one.py` computes each resultant as an integer
determinant of multiplication modulo Pₘ, with exact Bareiss elimination.
It uses trial division and the CRT for the finite remaining search.
Running it with `--sympy` checks all 255 integers by the polynomial
resultant and checks each retained line's lift list by direct enumeration
of the whole period. Both modes reproduce `coefficient-one.json`.
These are integer computations and a mathematical proof. This
classification has no Lean kernel receipt.

## A uniform short-interval obstruction

Let L≥3 be an integer. If four integer marks of any normalized exponential
line over F_p lie in some interval of diameter L, then

    p ≤ (6 L³)^(2L).

Indeed, for p≤L the assertion already holds. Otherwise translate the
four marks to 0<d<e<n≤L together with 0, renormalizing at the first mark.
For m=e,n put F_m(T)=d(Tᵐ−1)−m(Tᵈ−1). A normalized solution gives
F_e(G)=F_n(G)=0 and Gᵈ−1=sd≠0.

Suppose the two polynomials have a common complex root z with
zᵈ≠1. The constant term of F_e is e−d≠0, so z≠0. Set
s=(zᵈ−1)/d≠0. At x=0,d,e,n we would have zˣ=1+sx, forcing four
distinct real zeros of the smooth real function

    |z|^(2x) − [1+2 Re(s)x+|s|²x²].

If |z|≠1, its third derivative is (2 log |z|)³ |z|^(2x), which
never vanishes, contradicting three applications of Rolle's theorem.
If |z|=1, it is a nonzero quadratic. For the enlarged class of
nonprimitive bases three marks can occur at arbitrarily large primes:
G=−2, s=−3 gives offsets 0,1,3 for every prime p>3.

Put g_m=gcd(d,m). The roots of F_m among d-th roots of unity are
exactly the g_m-th roots of unity; they have multiplicity exactly two.
At any such root ζ the first derivative vanishes and the second equals
dm(m−d)ζ^(−2). Thus P_m=F_m/(T^(g_m)−1)² belongs to Z[T] and P_e,P_n
are coprime over C. Their integer resultant R is nonzero. In F_p the
denominator at G is nonzero, since g_m divides d and Gᵈ≠1. Hence p
divides R. A constant nonzero P_m causes no difficulty; for p>L its
leading coefficient d stays nonzero.

The power series (1−T^g)^(−2) has coefficient k+1 at exponent kg, zero
elsewhere. Since F_m has just three coefficients each bounded by L,
each coefficient of P_m has magnitude ≤3L(L+1). Its degree is ≤L,
so its coefficient-vector Euclidean norm is ≤6L³. The Sylvester
determinant has at most 2L rows, each with that norm bound.
Hadamard's inequality gives the stated estimate. In particular all
windows of any fixed length contain at most three marks for every
sufficiently large prime, uniformly over field parameters and origins.
For large p the same conclusion holds for L smaller than a sufficiently
small constant times log p/log log p.

## Consequences for field certificates at growing horizons

A single regular Ruzsa component over F_p contains at most p−1 different
marks since each has a different nonzero label. At horizon H≥2 it must
supply 2ᴴ+1 marks. A coefficient-D prefix supplies five marks by 48D.
For integer D≥1 the preceding bound gives

    (2ᴴ+2) ≤ p ≤ (6(48D)³)^(96D).

Consequently D is at least a constant times H/log(2+H) for this
one-component family. The claim concerns the regular graph certificate
class; unrestricted Sidon witnesses may use other constructions.

There is a finite horizon bound for any fixed number r of such
components and K additional marks, under *any* prescribed finite
upper bound for each fixed rank. Choose k so its required 2ᵏ+1
marks exceed K+3r, and let L be that rank's bound. One component
then contains at least four of the marks through L. Its prime is
≤(6L³)^(2L), so its total size has a bound depending only on L.
Remove that component and increase K by the size bound. Iterating
at most r times reduces to a finite total number of marks. This
allows different primes, affine parameters and lifts in every
component and every candidate horizon. As in the verified packet, each
component selects at most one integer lift per nonzero field label.
The local four-point inequality and the H15 small-window exclusion hold
even without this global lift restriction.

The same bound controls every arithmetic progression with positive step u.
Write four marks as x₀+u j and translate the least index to zero. Their
multiplicative coordinates are an exponential with base Gᵘ, and their
additive coordinates form an affine function of j with slope multiplied
by u. Dividing by the common nonzero label at the first hit gives the same
normalized equations. When p does not divide u, the slope remains nonzero,
so four hits in an index interval of diameter L force p≤(6L³)^(2L).
When p divides u, all the additive labels coincide and a component
with at most one lift per label has at most one hit. Thus the component
obstruction also applies to windows whose location and step vary with
the horizon. The one-lift assumption is necessary in the second case:
a period p(p−1) repeats a given graph label at arbitrarily many integers.

An explicit version bounds the horizon from the number of components.
Fix D≥1, r components and at most K additional marks. Put N₀=K+3r+2.
For 0≤i<r take jᵢ to be the least j with 2ʲ≥Nᵢ, put
Lᵢ=D(jᵢ+1)4^jᵢ and set Nᵢ₊₁=Nᵢ+(6Lᵢ³)^(2Lᵢ). Suppose every
level k≤H admits a progression of index diameter at most D(k+1)4ᵏ
containing 2ᵏ+1 distinct marks. Then 2ᴴ<Nᵣ. Indeed, if H<jᵢ at
any stage, minimality of jᵢ gives 2ᴴ<Nᵢ. Otherwise the window at
level jᵢ contains at least Nᵢ+1 marks. At most Nᵢ−3r−2 marks are
outliers or belong to components already removed, so some remaining
component contributes four hits. Its global size is bounded by
(6Lᵢ³)^(2Lᵢ). Removing it preserves the bookkeeping for the next
stage. After r removals even the total number of marks is less than Nᵣ.
The progressions at different levels can be chosen independently.

The field equation is classical. Work on modular exponential curves
in short boxes provides related concentration estimates; the
four-point argument here specializes to integer offsets on the same
affine line. This is an obstruction to a certificate strategy rather
than a resolution of Erdős 1191. [Modular exponential curves in
short boxes](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/online/113447/product-of-subsets-of-small-intervals-and-points-on-exponential-curves-modulo-a-prime)

## A shorter characteristic bound from rank loss

For four hits of index diameter L≥3 the same argument gives the stronger bound

    p ≤ (√2 L)^(2L−3).

Use the original three-term polynomials Fₑ and Fₙ above. Write h=gcd(d,e,n). Their common roots in characteristic zero are precisely the h-th roots of unity, each of common multiplicity two by the derivative calculation. Thus the polynomial gcd has degree 2h. The Sylvester matrix of these polynomials has e+n columns and rank r=e+n−2h over the rationals: the kernel of (A,B)↦AFₑ+BFₙ, with deg A<n and deg B<e, consists of the multiples of the primitive syzygy (Fₙ/gcd,−Fₑ/gcd) by arbitrary polynomials of degree <2h. At least one r-by-r minor is a nonzero integer.

Suppose p>L. The leading coefficient d stays nonzero and the factor (Tʰ−1)² still divides both polynomials. The field element G is an additional common root because Gᵈ−1=sd is nonzero. The gcd degree over the field is at least 2h+1 and the Sylvester rank falls below r. Hence p divides each of its integer r-by-r minors, in particular a nonzero one. In the row orientation of the Sylvester matrix each row is a shift of the three coefficients d,−m,m−d for m=e or n. Its Euclidean length is at most √2 m, so Hadamard bounds the minor by (√2 L)^r. Finally e<n≤L and h≥1 imply r≤2L−3. The case p≤L is immediate. For instance at offsets (0,4,31,142) the gcd degree rises from two to three modulo 33287; at (0,6,44,47) it rises from two to three modulo 281.

For a single unit-affine component of coefficient D, use the least mark as anchor, the next two marks at offsets d≤D and e≤8D, and the fourth at n≤48D. This gives p≤(48√2 D)^(56D−2). Since the horizon H requires p≥2ᴴ+2, asymptotically D≥(log 2/56−o(1))H/log H. If D≥H there is nothing to check; otherwise log(48√2D)≤log H+O(1). The one-lift condition used to bound the size of the component is as above.

## Sources for the obstruction method

Patrick White's *Erdős Problem a Day* report on problem 44, dated July 25, 2026, records earlier resultant and characteristic computations for specific normalized Ruzsa quadruples, including {0,1,3,11} and {0,1,4,11}, and finite seeds excluded from several classical families. After removing the common trivial square (T−1)² from our polynomials for these two samples, the residual resultants are 224=2⁵·7 and 5491=17²·19. These are consistent with the earlier larger elimination integers, 2016=3²·224 and 197676=6²·5491. That prior work establishes the use of finite-field elimination for fixed seeds. The W96 calculations above apply a uniform four-point interval bound and solve the finite rank optimization for the actual packet parameters. [Earlier finite-seed results](https://www.erdosproblemaday.com/day/44-sidon-density-completion)

Cinna Davis, working with GPT-6.2 Astra, gives a separate obstruction from bounded-order linear recurrence models for fixed infinite prefixes and boundedly many exceptions. Her discussion includes affine Singer, Bose–Chowla and Ruzsa sets. It gives a logarithmic bound in order three and finiteness along unbounded characteristics. It also establishes a deletion barrier for near-origin translated classical blocks and credits the far-translation construction to Krückeberg and O'Bryant. This supplies earlier qualitative and structural context for W96's quantitative finite-packet and multiple-component statements. [Davis, *Erdős–Krückeberg conjecture*, source revision f80374b](https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/)
