> Historical proof, superseded by the stronger elementary theorem for every prime and every exponent e<=p. See prime-power-elementary-palette-theorem.md and elementary-prime-power-independent-review.md. The longer proof below remains valid ordinary mathematics.

# Independent audit: universal product palettes modulo prime cubes

Reviewer: w32 / pr_audit.
Date: 2026-12-04.
Verdict: ACCEPTED as a complete ordinary mathematical proof for every prime p>=5.
This removes the earlier conditional wording in the review of the new remaining case. It is not a Lean checker receipt, a novelty claim, or a proof of Erdos661.erdos_661.

## 1. Statement and audited dependencies

Let p>=5 be prime, M=p^3, R=Z/MZ, and Q(x,y)=xy. For arbitrary A,B subset R^2, put D=Q(A-B), a=|A|, b=|B|, k=|D|. Then
  ab<=M^2 k^2=p^6 k^2.                                (1)

Dependencies read or independently reviewed:

| Input | math-work source blob | Audit outcome |
|---|---|---|
| Universal prime-square product theorem P2 | f63897b4a02ef13c2dac9a780c3fa0e4f72f663b | Complete p>=5 case split and constants checked |
| Finite set-to-weight transport theorem | 8d18149f31d94607312f84236d4c3a1f895c2e6f | Exact constant retained; no extra regularity hypothesis |
| At most one full last-lift fiber | 9fb01f5360342008e79c7ebe721c70e7aed913fa | Uniform p>=5 proof checked; prior review 54b6e3d5de77341b7372e07238f51f627a68c521 |
| Regular top-fiber criterion | Section 7 of 1e4a086e532efbd00439922b47a38ce0be333678 | Rechecked directly below |
| Prime-field product theorem P1 | Previously reviewed finite-field proof | Used only in the central crossed-strip pair |

The prime-square note's final historical sentence saying the weighted extension is unproved is superseded by the separate transport proof; it is not an assumption of P2.

### Check of P2 and its weighted input

The product-phase matrix at modulus m has norm m*gcd(t,m), obtained from blocks of its row Gram matrix. Therefore an interpolator equal to one on the palette has certificate cost sum |alpha_t| gcd(t,m).

At m=p^2, the primitive kernel gives energy S/phi with S=sum s(p-1)/(p-s), and S<=k^2 whenever no fiber is full. A full fiber alone has cost p. A full fiber plus one point has cost at most p+1 using the cosine correction, since p>=5. For k>=p+2 and 2k<p^2, the Parseval criterion applies because
  (p+2)(p^2-p-2)-(p^3-p)=(p-4)(p+1)>=0.
For proper palettes with 2k>=p^2, missing-value matching gives a+b<=p^4 and the target follows; a full palette uses the ambient cardinality bound. These are exhaustive.

The transport theorem says that an all-subset inequality
  sqrt(|U||V|)<=m |Q(U-V)|
implies, for arbitrary nonnegative finite weights,
  ||f||_2 ||g||_2 <=m sum_c max_(Q(x-y)=c) f(x)g(y).     (W_m)
Its survival-function proof uses strict thresholds, piecewise affine quantile transport, and the inequality (sqrt(sT(s)))'>=sqrt(T'(s)). The normalization and endpoint changes of variables are valid. Thus W_(p^2) follows from the audited P2 theorem without a new conjecture.

The same general transport theorem applies to multiplication on F_p^*: |UV|>=max(|U|,|V|)>=sqrt(|U||V|) gives weighted constant one. No field-distance assertion is being substituted for this simpler group statement.

## 2. The regular-zero-top-fiber case is proved, not assumed

Put q=p^2 and reduce the point sets modulo q. For c in (Z/qZ)^2 let A_c be its final-lift fiber, and define f(c)=sqrt(|A_c|); similarly g.

For a coarse palette value z modulo q, let s_z be the number of values of D above z. Each point fiber has at most p^2 points.

If two coarse points have a coordinate difference that is a unit modulo p, fix an opposite point. There are p choices for one coordinate in the first fiber. For each such choice, varying the other final digit maps injectively into the s_z permitted product lifts. Therefore each nonempty point fiber in this pair has size at most p*s_z, and
  f(c)g(d)<=p*s_z.                                     (2)

If both coordinate differences are divisible by p, every product is unchanged by changing the final lifts. Indeed, a linear increment is p^2 times a multiple of p and the quadratic increment is divisible by p^4. Such a coarse pair has Q(c-d)=0 modulo p^2.

Write s=s_0=|D intersect p^2 R|. If s=0, a singular pair cannot have both point fibers nonempty. If s=p, the trivial bound f(c)g(d)<=p^2 is exactly p*s. Consequently (2) holds for every coarse pair whenever s is zero or p.

Applying W_q gives
  sqrt(ab)<=q sum_z p*s_z=pqk=Mk.
This proves all cube cases with an empty or full top fiber over zero.

## 3. Reduction to the genuinely remaining palette configuration

Empty masks satisfy (1) immediately, so assume a,b>0.

The independently checked interpolation theorem handles palettes with at most one full fiber under R -> Z/p^2Z. Section 2 handles s=0 or s=p.

The only remaining situation has
  1<=s<=p-1,
  at least two full nonzero top fibers,
  k>=2p+s.                                            (3)
The last inequality follows because the partial zero fiber is disjoint from the two full fibers, each of size p.

## 4. Projection classification is exhaustive

If both A and B use at least two first-coordinate residues modulo p, then for each fixed first coordinate of A one can choose a point of B whose first-coordinate difference is a unit. Varying A's second coordinate injects that vertical fiber into D, so its size is at most k. Summing over M first coordinates gives a<=Mk. The symmetric argument gives b<=Mk. Their product proves (1).

The same argument applies if both second-coordinate projections use at least two residues.

Otherwise choose a set with singleton first-coordinate projection and a set with singleton second-coordinate projection. If these are the same set, that set lies in one point fiber modulo p. If they are different sets, the sets lie in crossed coordinate strips. This covers every remaining pair; the cases need not be disjoint. No unsupported shape classification is required.

## 5. One point fiber modulo p

Suppose A lies over one point of F_p^2. Then a<=p^4. Fix a point of A; translation injects B into Q^(-1)(D).

The exact product-fiber counts in R are:

| Product value | Number of representations (x,y) |
|---|---:|
| valuation 0 | (p-1)p^2 |
| valuation 1 | 2(p-1)p^2 |
| valuation 2, nonzero | 3(p-1)p^2 |
| zero | (4p-3)p^2 |

For a nonzero value of valuation v, partition the valuation of x between 0 and v; each part contributes (p-1)p^2. For zero, x of valuations 0,1,2 contributes three such terms, and x=0 contributes p^3.

Let epsilon indicate whether zero belongs to D. Values outside p^2R have valuation zero or one, so
  |Q^(-1)(D)|
    <=p^2[2(p-1)(k-s)+3(p-1)s+p*epsilon]
    <=p^2[2(p-1)k+(p-1)s+p].                          (4)

For a general palette this is an upper bound, not an equality: unit values may have fewer representations.

Combining a<=p^4 and (4) proves (1) if
  k^2>=2(p-1)k+(p-1)s+p.
At k=2p+s the difference is
  s^2+(p+3)s+3p>0.
It increases for larger k, since the next integer step adds 2k-2p+3>0. Thus (3) proves the required estimate. The argument is symmetric if B is the point fiber.

## 6. Crossed strips, including all normalization factors

Translate the common coordinate origin so that A has first residue zero and B has second residue zero. Write their point fibers modulo p as
  A_v: residue (0,v),    B_t: residue (t,0).
Put
  f_v=sqrt(|A_v|), g_t=sqrt(|B_t|),
  F^2=sum_(v!=0) f_v^2, G^2=sum_(t!=0) g_t^2.
Thus a=f_0^2+F^2 and b=g_0^2+G^2.

Let
  k_c=|{d in D:d=c modulo p}|,
  k_0=|D intersect pR|,
  u=sum_(c!=0)k_c=k-k_0.

### Central pair

A_0 and B_0 are contained in pR^2. Divide their coordinates by p and reduce modulo p. Each reduced point has p^2=q original lifts. Their reduced palette has size at most s, because the original products are p^2 times the reduced products. P1 gives
  f_0 g_0<=q*p*s.                                     (5)

### One central and one noncentral axis point

For t!=0, first-coordinate differences between A_0 and B_t are units, and every product is in D intersect pR. There are q possible first coordinates in either point fiber. Fixing an opposite point and slicing as above gives
  f_0 g_t<=q*k_0.
Summing squares over at most p-1 nonzero t yields
  f_0 G<=sqrt(p-1) q k_0.                              (6)
Interchanging the two coordinates likewise gives
  g_0 F<=sqrt(p-1) q k_0.                              (7)
If either local fiber is empty the product bound is immediate; no opposite point is then needed.

### Two noncentral axis points

For v,t!=0, products have base color -vt. The same q-coordinate slice bound gives
  f_v g_t<=q*k_(-vt).                                  (8)
Apply the weighted multiplication inequality on F_p^*, which has constant one. With h_c=max_(-vt=c) f_v g_t, (8) yields
  FG<=sum_(c!=0)h_c<=q*u.                              (9)

### Combining the four pieces

Expansion of ab and (5)-(9) give
  ab=(f_0g_0)^2+(f_0G)^2+(g_0F)^2+(FG)^2
     <=q^2[p^2 s^2+2(p-1)k_0^2+u^2]
     <=q^2[p^2 s^2+2(p-1)k^2].

From (3), k>=2s. Therefore
  ab<=q^2[p^2/4+2(p-1)]k^2<=p^2 q^2 k^2=M^2 k^2.
The numerical inequality is safe: 2(p-1)<=p^2/2 follows from (p-2)^2>=0, already stronger than needed.

## 7. Final scope

The interpolation case, regular-zero case, rich-coordinate case, point-fiber case, and crossed-strip case exhaust arbitrary masks. The lower-exponent statements used are proved inputs, not unresolved hypotheses. The universal P3 theorem for p>=5 therefore passes this independent ordinary-mathematical audit.

For split primes p=1 modulo 4, a square root of -1 lifts modulo p^3, and the invertible split-coordinate change transfers the result to x^2+y^2. This is a finite modular statement. Any use in the distinct-integer residue envelope still requires the separately established fixed-modulus arithmetic weights. No actual real-distance lower bound or root-problem completion follows from (1).
