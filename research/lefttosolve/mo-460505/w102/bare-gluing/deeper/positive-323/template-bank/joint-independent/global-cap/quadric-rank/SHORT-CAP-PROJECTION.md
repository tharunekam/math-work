# Projection of the short cap from a nonshort point

In a regular W102 ternary geometry on 2,187 points, the 112 short projective directions form a cap S in PG(6,3). Each vector host is a projective plane with four short directions. Each nonshort point belongs to exactly one such host. [Original W102 cap-section proof](https://github.com/tharunekam/math-work/blob/b64214ec2bc8459016e98b38bdd3a4be5cb333ce/research/lefttosolve/mo-460505/w102/constructions/CAP-SECTIONS.md)

**Every nonshort point v lies on at most 50 secants to S. At least 12 lines through v contain exactly one short point.**

Project from v onto PG(5,3). A fibre consists of the three points of a projective line through v after removing v. Let d and s count fibres containing respectively two and one point of S. Then 2d+s=112. No fibre contains three short points.

Let H be the unique vector host through v. At most two double fibres lie in H because the secants through v pair off distinct points of its four-point cap. Consider a double fibre outside H. Its third point x is nonshort. The vector host through x does not contain v, since otherwise it would be H and would contain the whole fibre. Projection is an isomorphism from this host to a projective plane. The four short points of the host project to a quadrangle and the image p of x is outside that quadrangle.

Every exterior point of a ternary projective quadrangle is on at least one of its six secants. In fact three diagonally opposite pairs of secants give three distinct diagonal points. Each diagonal is on two secants, and each remaining exterior point is on at most one. The six secants contain twelve exterior incidences in total, accounting for all six remaining exterior points.

Choose one secant through p and let q,r be its two marked points. The inverse image of their quotient line is a projective plane containing both cap points above p and at least one each above q and r. Its total is at most four. Thus q,r are singleton fibres, and their quotient line contains no second double fibre. Choosing one pair {q,r} for each double fibre outside H gives an injection into the unordered pairs of singleton fibres. We obtain d−2 ≤ s(s−1)/2. With d≥51 we would have s≤10, hence d−2≥49 and s(s−1)/2≤45. The proposed bounds follow.

## Variable lifts of a 56-cap

Let T be any 56-cap of PG(5,3). For each of its points independently choose two of its three lifts. The result is a 112-cap of PG(6,3): a line through v meets at most two chosen points in a single fibre, and every other projective line maps bijectively to a line in the quotient. All 3⁵⁶ subsets from this construction have 56 secants through the omitted centre v. None can be the short cap of a completion.

The Hill 56-cap lies on the elliptic quadric of PG(5,3). Every one of these lifted 112-caps therefore lies on the rank-six cone over that quadric, whichever lift is omitted at each point. By the quadrics theorem the vanishing space has dimension exactly one. This shows that the general quadratic evaluation rank bound 27 is sharp, including among hyperplane-blocking 112-caps. [Bierbrauer and Edel, section 3](https://www.mathi.uni-heidelberg.de/~yves/Papers/CapSurvey.pdf)

For the Hill 56-cap every quotient hyperplane meets T in 11 or 20 points. This ensures every projective hyperplane through v meets every lifted cap. A hyperplane avoiding v is the graph of a linear form in split coordinates. It misses a lifted cap precisely when the omitted member of every fibre agrees with that form. Distinct linear forms yield distinct omission functions because T spans the six-dimensional quotient vector space. Exactly 3⁵⁶−3⁶ of these lifted caps in fixed coordinates therefore meet every projective hyperplane. The secant bound excludes them as well. This counts subsets with fixed T and centre, allowing projective equivalences. [Edel, Ferret, Landjev and Storme, section on the Hill cap](https://www.yvesedel.de/Papers/EFLS.pdf)

## Elliptic cone

If S is contained in a rank-six elliptic quadric cone, write v for its radical point. The 280-plane saturation proof gives v outside S and exactly four short points on every inverse image of an isotropic quotient line. Among the four fibres in such a plane the multiplicities are either 2,2,0,0 or 2,1,1,0. The type 1,1,1,1 would leave v on no quadrangle secant. Each quotient point of the elliptic quadric is in ten such lines, so counting doubles over all 280 planes gives 28≤d≤56. The 50-secant result strengthens this to 28≤d≤50 and 12≤s≤56. [Quadratic cap proof](QUADRICS-THROUGH-112-CAPS.md)
