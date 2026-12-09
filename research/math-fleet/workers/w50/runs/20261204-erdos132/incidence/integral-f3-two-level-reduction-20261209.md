# Integral realization gives a two-level F3 residue geometry

Date: 2026-12-09. Independent W50 arithmetic note; no Lean verdict or root claim.

## Exact reduction

Use the stock-checked anchored integral realization theorem at workflow run
47717898983 (head `fc7b520deeddb708a40f36a206f8a257a57b6f1c`). It gives an
injective integer-coordinate realization preserving every equality and strict
ordering among pairwise squared distances. Translate one anchor to the origin
and use the aligned second anchor ((s,0)), where (s) is a positive integer.

Let (3^k) be the largest common power of 3 dividing every coordinate of
every point. This exponent is finite because the second anchor has nonzero
coordinate (s). Divide all coordinates by (3^k). The resulting integer
configuration (Y) still has anchor (0), and its residues modulo 3 are not
all zero. Now scale by 3 and put (X_i=3Y_i). This final scaling preserves the
entire distance equality/order profile.

For every pair (i,j), both coordinates of (X_i-X_j) are divisible by 3.
If (Y_i,Y_j) have different residues in (mathbf F_3^2), then
(Y_i-Y_j
otequiv(0,0)pmod 3). Since (-1) is nonsquare in (mathbf F_3),
[
  (Y_{i,1}-Y_{j,1})^2+(Y_{i,2}-Y_{j,2})^2
otequiv0pmod3.
]
Consequently
[
 v_3(|X_i-X_j|^2)=2.
]
If (Y_i,Y_j) have the same residue, both coordinate differences are
divisible by 3, so
[
 v_3(|X_i-X_j|^2)ge4.
]
There is no grade 3. Since the residues are not all equal and there are only
nine residue classes, for (nge10) at least one class contains two sites.
Thus both the grade-2 cross-class stratum and a nonempty deeper internal
stratum occur.

This is a rigorous conditional-to-integral normalization followed by an exact
two-grade 3-adic profile. It does not assume a prime divides the original
unscaled coordinate differences: the final common dilation is essential.

## The residue graph is six affine triples

For a cross-class edge, its leading squared-norm residue is
(q(u,v)=u^2+v^2in{1,2}). For (q=1), the allowed nonzero differences are
((pm1,0),(0,pm1)). The corresponding graph on (mathbf F_3^2) is the
union of the three horizontal and three vertical affine lines, each line
being a (K_3). For (q=2), the allowed differences are
((pm1,pm1)); the graph is the union of the three lines in each of the two
diagonal directions, again six (K_3)'s. Every allowed residue pair belongs
to exactly one line in its family, and every residue vertex lies on exactly
two lines of that family.

An actual squared-distance color of grade 2 has one fixed leading residue
(qin{1,2}). Its edges therefore lie in the six-line graph for that (q).
This makes the outstanding first-layer estimate a structured six-triangle
problem, not an arbitrary nine-partite graph. The two- and three-fiber
diameter arguments apply locally on each affine triple, but summing the
linewise bounds naively double-counts vertices (each residue class is on two
lines) and only gives a factor-two estimate. The missing step is a global
overlap/compatibility inequality that improves this to at most (n) edges for
the largest grade-2 physical length, or otherwise extracts a second rare
length.

## What this does and does not establish

- The deepest realized squared-distance grade has a rare maximum by the
  ordinary planar diameter bound, independently of the number of residue
  classes.
- The first grade is now reduced to one of two explicit six-(K_3) residue
  graphs over (mathbf F_3^2).
- No global rarity bound for the grade-2 maximum is proved here.
- No arbitrary Euclidean configuration is claimed solved; no source was
  changed in the foreground W50 branch; no publication or ownership action
  was taken.
- The local valuation construction uses only integer coordinates and the
  explicit prime 3, so it avoids the separate global number-field/DVR
  existence problem for this normalized integral family. The remaining
  difficulty is combinatorial/geometric at the six-line first layer.
