# Finite registered coefficient field over Q5

FiveFiniteFractionField derives finite fraction-field dimension directly from a finite integral order. It uses the pinned fraction-ring ideal-span theorem to transport a finite set of generators. The same file proves injectivity of a DVR coefficient map from the nonzero image of its uniformizer.

FiveRegisteredFractionField applies these facts to the actual three-step monic radical order. It derives a finite module over Z5, an injective Z5 coefficient map from the previously proved nonvanishing of5, and a compatible Q5 algebra on the order's actual fraction field. This supplies the original-base hypotheses needed by finite normal-closure and residue-correction constructions.

The parent agent's actual closed-fibre inversion RingEquiv was adopted from55632839a80c4a0727c50375cdaf468e771d1b05 asFiveClosedInversion.lean. It remains pending native verification together with this checkpoint's new modules.
