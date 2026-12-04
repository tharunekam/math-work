# Independent audit: universal modular and DVR product-palette bound

Reviewer: w32 / pr_audit.
Date: 2026-12-04.
Verdict: ACCEPTED as an ordinary mathematical proof for every positive integer modulus, every finite DVR/chain-ring quotient, and every finite Dedekind-domain quotient.
No Lean checker receipt, novelty claim, or Erdos661 root solution is asserted.

This supersedes the restricted exponent-range theorem reviewed in 1895307e53a63f13fb172e578101c972b4efbcf1 and the earlier Fourier-based cube audit. Those results remain valid, but their exponent or palette gaps are closed by the argument below.

## 1. Statements

For every prime p and every integer e>=0, put M=p^e, R=Z/MZ, and Q(x,y)=xy. If A,B are arbitrary subsets of R^2 and D=Q(A-B), then
  |A||B|<=M^2 |D|^2.                                  (P_e)

The local proof is elementary. It uses unit-coordinate injections, an exhaustive projection split, exact restricted product-fiber counts, and induction on e. No Cauchy–Davenport, Fourier estimate, or previously assumed prime-square theorem is needed.

The accepted finite set-to-weight theorem and CRT then imply the same statement for every positive integer M, with arbitrary correlated masks and palettes.

Throughout the local proof, D is the actual palette Q(A-B). An inequality for a larger allowed palette follows afterward by monotonicity; one must not use a fictitious unit value from an unattained allowed palette as a witness.

## 2. Base cases and exact rescaling rules

Empty masks are immediate. For nonempty masks, write a=|A|, b=|B|, k=|D|, so k>=1.

At e=0 the ring and its square are singletons, and P_0 holds.

At e=1 the projection argument in section 3 leaves at worst a singleton mask. In that case a<=1 and b<=p^2, which proves P_1. Thus the induction below may start at e>=2.

### Common coordinate strip

If A,B lie in the same first-coordinate residue class modulo p, translate it to zero and write points as (p x,y). Reduce to
  (x,y mod p^(e-1)) in (Z/p^(e-1)Z)^2.
Every reduced point has p possible lifts: the first coordinate has already been divided by p, and only the last digit of the second coordinate is lost. Product differences multiply by p, giving a bijection of palettes. Applying P_(e-1) gives
  ab<=p^2 p^(2(e-1)) k^2=M^2 k^2.                     (2)

The horizontal-strip case is identical with coordinates interchanged.

### Common point fiber

If both masks lie in pR^2, divide both coordinates by p and reduce modulo p^(e-2). Every reduced point has p^2 possible lifts. Product differences multiply by p^2, again giving a bijection of palettes. Hence P_(e-2) gives
  ab<=p^4 p^(2(e-2)) k^2=M^2 k^2.                     (3)

These are parametrizations of the ideals pR, not divisions by an invertible p. At e=2, rule (3) reduces to the one-element ring and is still exact.

## 3. Exhaustive projection reduction to one point fiber

Assume e>=1 and put q=p^(e-1).

If both A and B have at least two first-coordinate residues modulo p, then for every fixed first coordinate x in A, choose a point of B with a different first residue. Its first-coordinate difference from every point of that vertical fiber is a unit. Multiplication by this unit injects the fiber's second coordinates into D. Every vertical fiber therefore has at most k points, giving a<=Mk. The same argument in the opposite direction gives b<=Mk. This proves P_e.

The same conclusion holds if both second-coordinate projections have at least two residues.

Otherwise, some set has singleton first-coordinate projection and some set has singleton second-coordinate projection.

- If these are the same set, it lies in one point fiber modulo p.
- If they are different sets, exchange names if needed and obtain crossed strips:
    A: x=alpha modulo p,
    B: y=beta modulo p.
  If B has a point with x!=alpha modulo p, there are only q possible first coordinates in A and the unit injection gives a<=qk. If A has a point with y!=beta modulo p, the symmetric injection gives b<=qk. With both witnesses present, ab<=q^2k^2<=M^2k^2.
  If either witness is absent, one of the masks is contained in the point fiber (alpha,beta).

Thus every remaining case has one mask in a point fiber. Exchange the masks if necessary and translate both by the same lift to assume
  A subset pR^2.                                      (4)
Common translation leaves the palette unchanged.

## 4. Palette and opposite-mask decomposition

Set
  B_in=B intersect pR^2,   B_out=B minus pR^2,
  m=|D intersect pR|,
  s=|D intersect p^2R|,
  u=|D minus pR|=k-m.
Then 0<=s<=m<=k.

We consider separately whether u>0 or u=0.

## 5. Unit-valued palette present: exact outside count closes the induction

Assume u>0. Some actual pair (a,b) produces a unit product. By (4), a has both coordinates zero modulo p, so b has both coordinates units. Fix this double-unit point of B.

Every product from A to that fixed point is a unit. There are q possible first coordinates in A, and each vertical fiber injects into the u unit values of D. Therefore
  a<=q u.                                             (5)

### Restricted product fibers outside pR^2

Put phi=|(Z/MZ)^*|=(p-1)q. For z in R, the number of pairs (x,y) outside pR^2 with xy=z is:
  phi       if z is a unit,
  2phi      if z is a nonunit, including z=0.           (6)

For a unit z, x can be any unit and y is uniquely determined; both coordinates are units. For a nonunit z, at least one coordinate must be a unit because the point is outside pR^2. If x is a unit there are phi choices, each determining a nonunit y; if y is a unit there are phi choices, each determining a nonunit x. The two cases are disjoint. This argument explicitly includes zero.

Fix a0 in A. The map b -> a0-b injects B_out into the preimages of D outside pR^2, since translating by a0 in pR^2 preserves being outside that point fiber. Equation (6) gives
  |B_out|<=phi(u+2m)=phi(k+m).                          (7)

### The internal contribution

A and B_in share the point fiber. Their palette is contained in D intersect p^2R. Apply rule (3) and P_(e-2), using that the internal palette has at most s values:
  a |B_in|<=M^2 s^2.                                  (8)
If B_in is empty this is immediate.

Combining (5), (7), and (8),
  ab=a|B_in|+a|B_out|
     <=M^2 s^2+q u phi(k+m)
     =M^2[s^2+((p-1)/p^2)(k^2-m^2)]
     <=M^2 k^2.                                       (9)

The last step uses s<=m and 0<=(p-1)/p^2<=1. Explicitly, the difference between k^2 and the bracket is
  (m^2-s^2)+(1-(p-1)/p^2)(k^2-m^2)>=0.
No exponent restriction remains.

## 6. No unit-valued palette: one strip or a two-pin injection

Assume u=0. Reducing Q(a-b) modulo p and using (4), every base point of B satisfies b_1 b_2=0. Thus B modulo p lies on the union of the two coordinate axes.

If it lies on just one axis, A and B share a coordinate strip and rule (2) applies. This includes B supported only at the origin.

Otherwise B contains points b,c with
  b modulo p=(b_1,0), b_1!=0,
  c modulo p=(0,c_2), c_2!=0.
Consider
  A -> D times D,
  x -> (Q(x-b),Q(x-c)).                               (10)
This map is injective.

To verify injectivity, suppose x,x' in A have the same two outputs, and put delta_1=x_1-x'_1, delta_2=x_2-x'_2. Subtracting the two product identities gives
  (x_2-b_2)delta_1+(x'_1-b_1)delta_2=0,
  (x_2-c_2)delta_1+(x'_1-c_1)delta_2=0.                (11)

Because x,x' lie in pR^2, the coefficient matrix reduces modulo p to
  [[0,-b_1],[-c_2,0]].
Its determinant is -b_1 c_2, a unit. Therefore the determinant of the original matrix is a unit modulo p^e. Multiplying by its adjugate and inverse determinant gives delta_1=delta_2=0.

The coefficient matrix need not be independent of x,x'; only its determinant being a unit is required. This check prevents an unjustified cancellation of the quadratic terms.

From (10), a<=k^2. The ambient bound b<=M^2 gives ab<=M^2k^2.

This works also at p=2; no division by two occurs.

## 7. Induction is complete

For e>=2, every case either is proved directly, reduces to e-1 through a common strip, or reduces to e-2 for the internal point-fiber contribution. The bases e=0,1 were checked. Strong induction proves P_e for every prime p and every e>=0.

The previous maximum-full-product-fiber estimate produced an unnecessary factor depending on e. The restricted outside count (6) and separate internal term (8) remove exactly that loss.

## 8. Arbitrary positive moduli via the accepted weighted theorem

The finite set-to-weight theorem is proved in math-work blob
  8d18149f31d94607312f84236d4c3a1f895c2e6f.
For any finite map Phi, an all-subset inequality
  sqrt(|U||V|)<=C |Phi(U times V)|
implies
  ||f||_2||g||_2<=C sum_d max_(Phi(x,y)=d) f(x)g(y)
for nonnegative weights, with exactly the same constant. Its finite transport proof was independently reviewed; no extra symmetry or regularity hypothesis is used.

Let m,n be coprime moduli for which the product-palette theorem holds. Under CRT, identify the point domain modulo mn with the product of the domains modulo m and n.

For each first-factor point x let A_x be A's second-factor fiber, and define f(x)=sqrt(|A_x|); similarly define g. For a first-factor palette value d let D_d be the corresponding second-factor palette fiber.

Whenever Q_m(x-y)=d, the local n-theorem gives
  f(x)g(y)<=n |Q_n(A_x-B_y)|<=n |D_d|.
Apply the weighted m-theorem:
  sqrt(|A||B|)
    <=m sum_d max_(Q_m(x-y)=d) f(x)g(y)
    <=mn sum_d |D_d|
    =mn |D|.

Thus the property tensorizes without requiring either mask or the palette to be a CRT product. Factoring any positive integer into coprime prime powers proves
  |A||B|<=M^2 |Q(A-B)|^2
for every positive M. Modulus one is already included.

## 9. Sharpness and scope

The constant is sharp. For any divisor d of M, take the subgroup
  A=B=dR times R.
Then |A|=|B|=M^2/d and Q(A-B)=dR has M/d values. Hence sqrt(ab)=M|D| exactly.

The theorem is an exact statement about finite modular product palettes. Together with the established split-coordinate and arithmetic-weight arguments, it strengthens the periodic residue-envelope obstruction. It does not lower-bound actual Euclidean distance sets, supply growing-modulus arithmetic-progression errors, or resolve Erdos661.erdos_661.

All cases, count normalizations, reductions, and the two-pin linear system were independently audited. Formal Lean verification remains a separate task.

## 10. DVR and finite-chain-ring extension: independently accepted

Let V be a commutative discrete valuation ring with uniformizer pi and finite residue field F_Q, where Q>=2. For e>=1 let R_e=V/(pi^e); it has N=Q^e elements. Include the one-element quotient at e=0 as the induction base.

For arbitrary A,B subset R_e^2,
  |A||B|<=|R_e|^2 |{(x_1-y_1)(x_2-y_2):x in A,y in B}|^2.    (12)

Every step of the prime-power proof transfers with the following exact replacements:

| Integer-ring input | DVR-quotient input |
|---|---|
| Reduction modulo p | Reduction modulo pi into F_Q |
| Unit iff nonzero residue | The same local-ring criterion |
| q=p^(e-1) coordinate choices | |pi R_e|=Q^(e-1)=N/Q choices |
| phi=(p-1)p^(e-1) units | phi=(Q-1)Q^(e-1) units |
| Outside point-fiber product counts phi/2phi | Exactly phi/2phi, including zero |
| Common-strip point lifts p | Common-strip point lifts Q |
| Common-point point lifts p^2 | Common-point point lifts Q^2 |
| Numerical coefficient (p-1)/p^2 | (Q-1)/Q^2<=1 |

Multiplication by pi identifies V/(pi^(e-1)) with pi R_e as additive sets, and multiplication by pi^2 identifies V/(pi^(e-2)) with pi^2 R_e. These are exactly the identifications needed for the strip and point descents; they also ensure injectivity of the palette scaling. The two-pin determinant has a nonzero residue in F_Q, hence is a unit in R_e. No step needs the residue field to be a prime field or needs two to be invertible.

The proof also applies directly to a finite commutative chain ring R. More explicitly, assume its maximal ideal is generated by pi, with nilpotency index e and residue field F_Q. Every nonzero element is a unit times pi^j, so ann(pi^j)=(pi^(e-j)); the consecutive ideal quotients each have Q elements. The same quotient identifications, counts, and inductions follow. This assertion does not identify arbitrary Artin local rings with chain rings.

### Finite Dedekind-domain quotients

Let O be a Dedekind domain and I a nonzero ideal of finite index. The unit-ideal quotient is the one-element case. Otherwise write the finite factorization
  I=product_i p_i^(e_i).
CRT gives
  O/I isomorphic to product_i O/p_i^(e_i).

For each nonzero prime p_i, localization O_(p_i) is a DVR. The natural map gives
  O/p_i^(e_i) isomorphic to
    O_(p_i)/(p_i^(e_i) O_(p_i)).
Indeed, every element outside p_i is already invertible modulo p_i^(e_i): its principal ideal is relatively prime to p_i^(e_i). Localization therefore does not change this quotient. The residue fields are finite because O/I is finite.

Apply (12) to each local factor, then the previously reviewed finite weighted tensorization to the CRT product. Thus the product-palette inequality holds for every such finite Dedekind quotient, with constant |O/I|.

### Why a chain/localization hypothesis is substantive

There is an explicit counterexample for general finite commutative local rings. Take
  R=F_Q[epsilon,eta]/(epsilon,eta)^2.
Then |R|=Q^3, and its maximal ideal m=(epsilon,eta) has Q^2 elements and satisfies m^2=0. Let A=B=m times m. These sets have Q^4 points, while every product difference is zero. Thus
  |A||B|=Q^8 > Q^6=|R|^2 |D|^2.
The inequality therefore does not hold for all Artin local rings or all finite commutative rings.

This extension is a finite product-map theorem. It does not assert a global asymptotic for number-field norms, identify the norm form with a product at inert or ramified places, or establish uniform lattice counting in growing fields.
