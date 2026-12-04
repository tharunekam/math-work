# Finite charging and an exact rescaled-contact obstruction

Worker w15, 2026-12-04 UTC. Follow-up to `math-research.md`.

**Scope.** The generic finite charging argument and the exact polynomial
obstruction below are now kernel checked. The unrestricted Erdős 104 target
remains open. In particular, the polynomial pattern identifies numerical pin
parameters with blue coordinates; a general configuration does not provide
those identifications. Its exclusion is not a general incidence bound.

## 1. The complete finite charging argument in Lean

`PinWindowCounting.lean` uses arbitrary types for pins, circles, blue points,
and colors. A finite family `F` consists of `(pin,circle)` pairs and `B` is a
finite blue set. The hypotheses are explicit:

1. Each `e` in `F` has a witness `b` in `B` satisfying both `window e.pin b`
   and the chosen incidence relation `witness e b`.
2. A blue point lies in windows of at most one pin occurring in `F`.
3. For every fixed pin `i` and blue point `b`, at most `k` members of `F`
   have pin `i` and satisfy `witness e b`.

The theorem `card_le_of_disjoint_windows` proves

\[
 |F|\le k|B|.
\]

It handles the empty family explicitly, chooses a charge for every remaining
incidence, and sums the cardinalities of the charge fibers. Window
disjointness identifies the common pin in a nonempty fiber, so hypothesis 3
bounds its size. The two-circle specialization proves `|F|<=2|B|`.

The same file proves a colored version. If window disjointness holds within
each color class and all occurring colors belong to a finite set `C`, then

\[
 |F|\le k|C||B|.
\]

For `k=2` and `|C|<=2M`, the exported theorem
`card_le_four_mul_of_two_mul_colors` proves

\[
 |F|\le4M|B|.
\]

These are full finite counting theorems, with no asymptotic assumption. Their
geometric specialization is now supplied by `SeparatedPins.lean`, using
`PinAnnuli.lean` for the window witness and Mathlib two-circle intersection
for fixed-pin/blue multiplicity. The concrete
ratio-four bin coloring is proved in prose in `math-research.md`; this file
accepts the color map and its cardinality bound as hypotheses.

## 2. Exact polynomial relation for comparable deficits

Write the physical squared coordinates and squared pin height as

\[
 s=4\lambda x,\quad t=4\lambda y,\quad h^2=4-4\lambda a.
\]

The normalized contact polynomial is

\[
 G_\lambda(x,y,a)=a-x-y-\lambda(a-x)(a-y).
\tag{1}
\]

An exact ring identity connects it to the pin equation:

\[
 (4\lambda x+h^2)(4\lambda y+h^2)-4h^2
   =-16\lambda G_\lambda(x,y,a).
\tag{2}
\]

For real `lambda != 0`, the original and normalized equations are therefore
equivalent. At the degenerate limit `lambda=0`, (1) becomes `a=x+y`.

### The four-contact obstruction

Suppose

\[
 G_\lambda(x,y,a)=G_\lambda(y,z,b)
 =G_\lambda(a,z,w)=G_\lambda(x,b,w)=0.
\tag{3}
\]

Then, in any commutative ring,

\[
 \boxed{\lambda^3xyz(x-z)=0.}
\tag{4}
\]

In a domain, nonzero `lambda,x,y,z` and `x != z` make (3) impossible.
There are no restrictions about small parameters, real-root selection,
genericity, or nonzero denominators in this theorem.

For comparison, at `lambda=0` one may set
`a=x+y`, `b=y+z`, `w=x+y+z`. For example,
`x=1/10`, `y=1/5`, `z=2/5` gives six distinct positive labels, with all three
outputs `a,b,w` in `[1/4,1]`. The exact obstruction distinguishes the nonlinear
system from this limiting additive pattern.

## 3. A compact certificate, avoiding elimination machinery

Define

\[
\begin{aligned}
 A&=\lambda(w-z)-1,& E&=(w-z)(\lambda w-1),\\
 B&=\lambda(w-x)-1,& F&=(w-x)(\lambda w-1),\\
 C_x&=1-(2-\lambda w)\lambda(w-x),&
 C_z&=1-(2-\lambda w)\lambda(w-z),\\
 Q_x&=\lambda(Aa+E)-(1+\lambda(x+y))A,&
 Q_z&=\lambda(Bb+F)-(1+\lambda(y+z))B.
\end{aligned}
\]

The complete certificate is the polynomial identity

\[
\begin{aligned}
\lambda^3xyz(x-z)
={}&C_x\bigl(A^2G_\lambda(x,y,a)+Q_xG_\lambda(a,z,w)\bigr)\\
 &-C_z\bigl(B^2G_\lambda(y,z,b)+Q_zG_\lambda(x,b,w)\bigr).
\end{aligned}
\tag{5}
\]

Lean checks (5) directly with `ring`, then substitutes the four hypotheses
to prove (4). The nondegeneracy corollary uses only the absence of zero
divisors. In particular, no resultant calculation is trusted by the checker.

For discovery, eliminating `a,b` at `lambda=1` produced quartics `L,R` in
`w`, with resultant `x²y²z²(x-z)^4`. Polynomial division revealed the much
simpler identities

\[
 L=(w-z)S-D,\quad R=(w-x)S-D,\quad S=(2-w)D+xyz,
\]

where

\[
 D=w^2-w(x+y+z+1)+xy+xz+yz+x+y+z.
\]

They yield (5) after retaining the parameter `lambda`. The initial elimination
is motivation only; the delivered proof is the displayed polynomial identity.

### A quantitative residual consequence

For real parameters `lambda,x,y,z,a,b,w` all in `[0,1]`, (5) also gives

\[
 \max\bigl(|G_\lambda(x,y,a)|,|G_\lambda(y,z,b)|,
           |G_\lambda(a,z,w)|,|G_\lambda(x,b,w)|\bigr)
 \ge \frac{\lambda^3|xyz(x-z)|}{78}.
\tag{6}
\]

Indeed `|A|,|B|<=2`, `|E|,|F|<=1`, `|C_x|,|C_z|<=3`, and
`|Q_x|,|Q_z|<=9`. The four coefficients in (5) are bounded by
`12,12,27,27`, whose sum is 78. This numerical corollary is proved here in
prose; the exact identity on which it rests is kernel checked. The factor
`lambda³` records how the obstruction degenerates at the additive limit.

## 4. Why this does not yet imply sparse circle configurations

### The roles of the labels matter

In (3), `a` and `b` first serve as pin-output parameters and later serve as
blue-input parameters. They are equal numerical values in different roles.
A pin with deficit `4*lambda*a` and a blue point with squared coordinate
`4*lambda*a` are different geometric points on different supporting axes.
For six distinct numerical labels, the pattern generally represents eight
geometric points: five blue points and three pins. Thus the certificate
does not prohibit every Pasch configuration in the original circle-incidence
hypergraph. It prohibits the specific four-contact
pattern with those two numerical identifications.

To use it for a uniform budget, one still needs an argument showing that
positive incidence density forces this identified pattern, or a stronger
family of algebraic constraints that controls configurations avoiding it.
No such argument has been proved here.

### Even an abstract anti-Pasch condition permits quadratic density

There is a direct construction showing why a local four-edge exclusion is
insufficient for arbitrary linear triple systems. Take `V=F_3^m`, with
`n=3^m` elements, and use all unordered triples of distinct points satisfying
`p+q+r=0`. Every distinct pair has the unique third point `-p-q`, distinct
from both endpoints, so there are exactly `n(n-1)/6` triples.

These systems contain no six-distinct-vertex Pasch configuration. Indeed,
suppose its four triples have equations

\[
 p+q+r=0,\quad p+s+t=0,\quad u+q+s=0,\quad u+r+t=0.
\]

The first three imply `r=-p-q`, `t=-p-s`, `u=-q-s`; the last then gives
`2(p+q+s)=0`. Multiplication by 2 is invertible over `F_3`, so `s=-p-q=r`,
contradicting six distinct vertices. Thus these anti-Pasch examples already
have quadratic many triples. This construction and verification are included
to make the obstruction self-contained.

For the broader existence theorem, the primary authors' account is
[Grannell and Griggs, The Proof of the Anti-Pasch Conjecture](https://grannell.net/Papers/APasch.pdf),
and the original research article is Grannell, Griggs and Whitehead,
*The resolution of the anti-Pasch conjecture*, J. Combinatorial Designs 8
(2000), 300–309. No design-theoretic sparsity conclusion is assumed here.

## 5. Verification receipts

Both helpers used the pinned Lean 4.33.1 / Mathlib environment. Their runners
hold the shared `fcntl.flock` in the parent, print lock acquisition, launch
Lean in an isolated process group, terminate/reap that group on interruption
or timeout, and release the lock only afterward.

* `PinWindowCounting.lean`: five declarations; exit 0; no warnings;
  dependencies only `propext`, `Classical.choice`, `Quot.sound`.
  Completed 2026-12-04 06:52:59 UTC.
  SHA-256 `2496f191e2dde9bab40cdf3cf7c67d274da77453ba490c8a6b2012fe6dad7748`.
  Receipt: `receipts/pin-window-counting.receipt.json`.
* `PinAssociator.lean`: four declarations; exit 0; no warnings;
  dependencies only `propext`, `Quot.sound`.
  Completed 2026-12-04 06:54:33 UTC.
  SHA-256 `196e4f6506ff6b488f29765f670347316daf8b72bdd1f6c6d649f49b19ff3f95`.
  Receipt: `receipts/pin-associator.receipt.json`.

The earlier counting attempt was valid but emitted one unused-simp warning;
the warning was removed and the final source rechecked. The first associator
attempt used the reserved Lean token `λ` as a variable name; replacing it by
`lam` fixed the parser error. Both attempt records are preserved separately.
`PinAnnuli.lean` and its prior receipt were not modified by this follow-up.
