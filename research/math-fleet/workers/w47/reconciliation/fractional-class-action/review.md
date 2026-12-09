# Fractional ideal action and the existing class-group functor

The new source proves the image formula for an integral ideal under the pinned semilinear fractional-ideal ring equivalence. It proves agreement with the existing classEquiv on arbitrary chosen fraction fields and unit fractional-ideal representatives. It then identifies that action with ClassGroup.mulEquiv and derives the nonzero integral representative formula.

The source imports the existing FiveClassMapFunctor.lean and preserves its definitions. Five named axiom reports are requested. Native compilation is pending.

## Verified dependencies

The Mathlib commit is 0df444a360eaa60ab8c11dca51a86af692955474. The Lean commit is 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

- Mathlib/RingTheory/FractionalIdeal/Operations.lean provides ringEquivOfRingEquiv, its underlying semilinear map and its spanSingleton formula.
- Mathlib/RingTheory/FractionalIdeal/Basic.lean provides mem_coeIdeal.
- Mathlib/RingTheory/Ideal/Maps.lean provides mem_map_iff_of_surjective.
- Mathlib/RingTheory/Localization/FractionRing.lean provides semilinearEquivOfRingEquiv_algebraMap.
- Mathlib/RingTheory/ClassGroup/Basic.lean provides equiv_mk0, equiv_mk, mk0_surjective and mulEquiv.
- Mathlib/GroupTheory/QuotientGroup/Defs.lean provides congr_mk'.

The current default Mathlib branch has a convenience lemma named ClassGroup.mulEquiv_mk0 after a class-group map refactor. The pinned source requires the direct representative argument implemented here.

The existing class functor was read from worker source 3387e094. The new module is isolated at research/math-fleet/workers/w9061636/lean/FiveFractionalClassAction.lean. The owner can include it in the next necessary native geometry and divisor-action pass.
