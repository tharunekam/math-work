# Review of the single-strip denominator theorem

The auxiliary theorem in `w14_t15/positive_strip.md` has the stated limited
scope: it gives a necessary denominator bound for a positive third column
of this particular numerical strip. It neither excludes such a column nor
proves anything analogous for all six-root strips.

The opposite curve's two old points form the full rational basis according
to the exact rank and saturation receipts. The finite local condition is
necessary also for points with denominators: the function is regular in a
good reduction chart whenever x is nonzero, and all boundary reductions
are admitted. Closing the allowed finite group subset under M times both
generators is the correct projection to unrestricted coefficients modulo M.
Each stage enumerates every lift of the previous three residues. The
independent queue verifier therefore proves the congruence at every
coefficient height. It makes no assertion about infinitely refining these
neighborhoods to their centers.

The height defect follows from the two homogeneous Sylvester-adjugate
identities. At primitive integers, the output gcd divides the nonzero
resultant; this cancels the resultant in the real lower bound. Eight
multiplier coefficients, each bounded by a 7-by-7 determinant expansion,
give the factor 8! A^7 and bit defect 762. Applying this defect after six
exact doublings gives the rational Gram intervals. Polarization and
diagonal dominance yield the stated lower eigenvalue 60207/8192. A new
coefficient pair in the three residue classes has at least one absolute
coordinate at least M-1, so this lower bound is applicable without a
preexisting height restriction.

The rational product and difference height inequalities imply the root
height bound. Integral differences of cubes force the reduced denominators
of all three roots to be equal. For positive roots v/B<w/B, positivity and
the integer inequality w-v>=1 give w^2 <= (w-v)(w^2+wv+v^2)=Delta B^3.
This proves the denominator bound using the larger numerator w; it also
bounds B itself because Delta>=1. Positivity is essential here and is
explicit in the statement.

The root replay regenerates the native PARI finite tables and requires
byte-for-byte equality, reruns all thirteen residue stages, and recomputes
the rational height bounds. See `t15_review_receipts.json` for exact
commands, output hashes, and exit statuses. These are ordinary checker
receipts, not an official Lean check of the nine-cube target.
