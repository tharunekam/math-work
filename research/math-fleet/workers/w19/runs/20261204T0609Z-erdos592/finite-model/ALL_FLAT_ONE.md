# All positive fixed gap profiles with flat right height one

For any height u and any finite list xs of ternary heights, put X=u::xs
and let Y consist of |xs| ones. W19AllFlatOne.certificate gives three
physical trees and an ordered itinerary whose six projections are exactly
X,X; Y,X; and Y,Y. The represented records are positive on both sides.
For xs empty, Y has no gaps and still represents one actual cut.
W19AllFlatOne.triangle converts this physical certificate into an exact
triangle under the original fixed-record winning strategy, at every floor.
There is no upper bound on length, on the number of maxima, or on their
separation. The argument uses the standard Lean axioms only.

If an endpoint is three and therefore a maximum, it hosts the whole
opposing profile. With an endpoint two, either a three occurs or that
endpoint already dominates. The first three following a left endpoint
two, or the last three preceding a right endpoint two, satisfies the
corresponding crossing-host test. For unit endpoints and no three, the
first two, when present, is a valid host. With both endpoints one and
interior threes, take the first three. If its preceding interior contains
no two, the S constructor applies. If every later interior height is one,
the U constructor applies. In the remaining case W19FlatHardShape gives
the actual five-phase witness. This dispatches all finite shapes.

The manifest includes the six new source modules and their native checker
receipts. ALL_FLAT_ONE_DEPENDENCIES.json binds the complete transitive
local W19 source set and the loaded binary objects, and records direct
external Mathlib imports and the compiler/package pins. Each new source
compiled without warnings, placeholders or custom axioms. A fresh rebuild
of the full transitive closure is a separate verification operation.

The result concerns nonempty finite fixed profiles with flat right
height one. Other right profiles and the unrestricted adaptive game still
require separate arguments.
