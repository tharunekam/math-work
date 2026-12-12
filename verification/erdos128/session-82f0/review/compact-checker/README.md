# Compact conditional q leaf 3 prototype

This packet supplies an ordinary Lean integer certificate checker and a generated
instance for the already accepted expanded conditional leaf 3 at alpha 3/8.
The new Lean sources are complete source drafts, with no Lean compilation or
kernel acceptance claimed until the separate strict hosted gate succeeds.
The instance retains all 20 independent-set bounds, the heavy-set bound, and
the same seven signed branch assumptions as the expanded leaf. It proves
neither the full alpha 3/8 donor nor the full alpha 2/5 donor by itself.

## Attribution and source

Original donor graph and certificate framework: W9061604, W160, W17,
@AmfixXx, @sanchan, and source commit
cab699ae1168696a0bef6ff3be234429737df6b2.
Session sess-20261211-2255-82f0 supplies this integer encoding and generic
soundness implementation. The compressed source packet is pinned in the
manifest. The expanded reference passed run 48909571684.

The prototype imports the accepted QPrototype.Definitions only to retain its
literal predicates. It does not import or invoke the accepted QPrototype.Cell
proof. Compact.leaf3 has the same argument order as QPrototype.cell. The
independent literal guard can therefore retain its original statement and
bridge, changing only the imported proof module and the final theorem name.

## Exact representation and soundness boundary

The homogeneous linear system has 28 rows. Each row a*w >= b*mass(w) becomes
the integer normal 40*a - (40*b)*1. Coordinate product normals are 40 times
the coordinate basis. A capacity dual stores its positive natural denominator,
signed mass multiplier, and nonnegative natural inequality multipliers.
CheckDual checks every coordinate slack and its scalar threshold gap.
dual_sound proves the resulting real inequality without dividing by mass.
The zero-mass case remains covered.

Full symmetric 13 by 13 matrices avoid an upper-triangle enumeration theorem.
The full quadratic evaluation of symProd(a,b) is 2*lin(a)*lin(b). The integer
matrix energy2 is twice the actual half-energy matrix; its generic proof uses
only graph symmetry and zero diagonal. Every half excludes its pivot from
its selected mask, has exact half mass, and satisfies coordinate capacity
from its two checked duals.

For this leaf, D = 1000000. Let P be the sum of weighted product matrices,
S the sum of weighted square matrices, and H the sum of weighted energy2
matrices. The checked residual is

    3200*D - 25*P - 40000*S - 40000*H.

All 169 entries are nonnegative. Its quadratic evaluation gives

    3200*D*mass(w)^2 - 50*productTotal
      - 80000*squareTotal - 80000*halfTotal >= 0.

Product terms use only nonnegative coordinates and actual system rows.
Squares use mul_self_nonneg; their signed normals never become system rows
or capacity assumptions. The seven half weights are positive and sum to D.
The generic finite weighted-selection theorem then yields a valid half
with ordered energy at most mass(w)^2/25.

## Encoding authentication

The generator reconstructs the complete original q leaf from the integer
encoding and requires exact equality, including product and square weights,
half weights, masks, pivots, both capacity duals, and record order. It also
round-trips all 28 rows and the seven signed branch assumptions. Separately,
each of the 169 integer residual entries, divided by 80000*D, must equal the
original Fraction matrix residual computed through the pinned independent
review module. All integer capacity inequalities are checked exactly.
These checks authenticate the encoding; they do not replace Lean acceptance.

Run generate_data.py from any working directory. It verifies its immutable
inputs, writes only Compact/Data.lean and Compact/Leaf3.lean plus the two
JSON reports in this directory, and records the complete eight-module
source closure. Generic soundness files and all existing D1/QFull files
are left untouched. No signed URLs or external credentials are embedded.
