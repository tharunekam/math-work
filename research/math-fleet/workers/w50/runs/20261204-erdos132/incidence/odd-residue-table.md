# Direct odd-characteristic metric-table transfer (2026-12-08)

This is independent evidence on the scheduled W50 branch, not a canonical
proof or a claim on foreground work. The existing AlgebraicLabelGram and
WeightedGramDescent constructions give the polynomial residual and the
ordered-field factorization; this packet extends the reconstruction to an
arbitrary residue field even when all diagonal Gram pivots disappear.
The sources 958e78c376c42f9db8d69ae59d83468ed6f0cf89 and
54a014de8987897e00c31988ee98fcd2c065e693 are the completed F27 finite replays.

Let D be a normalized squared-distance table in a ring R admitting an
injective evaluation in the reals and a ring map rho to an odd-characteristic
field F. For an anchor a,b put d=D_ab, m_i=d+D_ai-D_bi and
G_ij=2d(D_ai+D_aj-D_ij)-m_i m_j. Real coordinates give G_ij=4 A_i A_j
where A_i is the oriented area determinant of the anchor displacement and
the i displacement. Consequently G_ij²=G_ii G_jj and
G_ij G_tt=G_it G_jt. These are division-free identities in R, and therefore
persist under rho even if no original noncollinear anchor remains
noncollinear after reduction.

If every reduced diagonal is zero, the square identity implies Gbar=0.
Otherwise select t with Gbar_tt nonzero, put c=1/Gbar_tt and
Y_i=Gbar_it. Then Gbar_ij=c Y_i Y_j. Subtracting the two diagonal residual
relations from twice the off-diagonal relation proves

  (mbar_i-mbar_j)^2+c(Y_i-Y_j)^2 = 4 dbar Dbar_ij.

If all off-diagonal Dbar_ij are nonzero, dbar is nonzero for distinct
anchors and the chart is injective. No assumption on integral coordinates
or a square root of the pivot is needed. This is strictly weaker than
requiring reduction of a fixed positive weighted chart with unit weight.

For F27, -1 is nonsquare: its multiplicative group has order 26, so a
square root of -1 would have order 4, which does not divide 26. Exactly
one of c and -c is a square for each nonzero c. Write c=s² or c=-s².
The first gives X²+(sY)²; the second gives (X+sY)(X-sY).
Both charts are invertible for s nonzero in odd characteristic. The
coefficient-zero case is rank one; pairwise nonzero norms imply the first
coordinate separates the sites. Each nonzero norm label has at most two
neighbors per site in rank one, hence at most n unordered edges.

The label map is well defined on physical labels because equal physical
squared distances are equal in R by the injective evaluation. It is
allowed to merge distinct labels. Multiplication by 4*dbar permutes
nonzero residue labels. At a characteristic-three place, physical squared
lengths in one doubling orbit differ by powers of four (including
negative powers), which reduce to 1 whenever both normalized labels are
units. Therefore the residue palette has at most the number of physical
doubling orbits. If there are at most eight, the F27 results apply provided
the physical labels are all units after one common normalization, the
residue field is exactly F27, and the finite classification and edge
transfer have been accepted. An original configuration need not have a
place satisfying these conditions. Algebraic-integer realization alone
does NOT guarantee a degree-three residue place or equal valuations.
No claim of such existence is made.

Single-label corner: four distinct vertices with every reduced pair label
d nonzero have residual diagonal 3d² and residual off-diagonal d² for
the two vertices outside an anchored pair. In characteristic three
the diagonals vanish, but d² does not, contradicting the square identity.
Thus a reduced configuration with n>=4 has at least two distinct labels.
This addresses possible collapse of the whole palette into one label.
For n<=10 use the earlier unconditional verified theorem; for n>=11
the finite palette classifications and rank-one argument give the rare
residue labels. Distinct rare residue labels each lift to a distinct
rare physical label by the edge-fiber containment argument in
ResidueRareTransfer.lean.

The source here is a Lean candidate. The workflow is a stock kernel gate,
not a receipt until a successful immutable run is available. No
unrestricted finite conjunct, degree-three place existence, canonical
unordered-edge integration, or kernel certification of the complete F27
eight-palette C++ enumeration is asserted.
