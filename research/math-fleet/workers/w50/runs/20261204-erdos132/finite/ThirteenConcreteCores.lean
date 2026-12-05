import ThirteenMatchingsAll
import ThirteenGeometricCores

namespace Erdos132.ThirteenGeometricCores
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.ThirteenMatchings

set_option maxRecDepth 18000

/-- The geometric selection lemma has no finite-certificate hypothesis.
All 74 separately kernel-proved first-edge certificates are used here. -/
theorem unconditional_cores {A : Finset Plane} (size : A.card=13)
    (wide : 7≤(spectrum A).card) (few : (rareDistances A).card≤2) :
    (∃ B ⊆ A, B.card=10 ∧ (spectrum B).card≤6) ∨
    ∃ B ⊆ A, B.card=9 ∧ (spectrum B).card≤6 ∧
      ∃ u ∈ rareDistances A, ∃ t ∈ rareDistances A, u≠t ∧ rareDistances A={u,t} ∧
        pairMultiplicity A u=4 ∧ pairMultiplicity A t=4 ∧
        Erdos132.OddScarceCore.MatchingOn A u ∧ Erdos132.OddScarceCore.MatchingOn A t ∧
        u ∉ spectrum B ∧
        (pairMultiplicity B t=1 ∨ pairMultiplicity B t=2) := by
  have checked : edges.all checkSecond = true := by
    exact packCons first_5 (packCons first_6 (packCons first_9 (packCons first_10 (packCons first_17 (packCons first_18 (packCons first_20 (packCons first_24 (packCons first_33 (packCons first_34 (packCons first_36 (packCons first_40 (packCons first_65 (packCons first_66 (packCons first_68 (packCons first_72 (packCons first_80 (packCons first_96 (packCons first_129 (packCons first_130 (packCons first_132 (packCons first_136 (packCons first_144 (packCons first_160 (packCons first_257 (packCons first_258 (packCons first_260 (packCons first_264 (packCons first_272 (packCons first_288 (packCons first_320 (packCons first_384 (packCons first_513 (packCons first_514 (packCons first_516 (packCons first_520 (packCons first_528 (packCons first_544 (packCons first_576 (packCons first_640 (packCons first_768 (packCons first_1025 (packCons first_1026 (packCons first_1028 (packCons first_1032 (packCons first_1040 (packCons first_1056 (packCons first_1088 (packCons first_1152 (packCons first_1280 (packCons first_1536 (packCons first_2049 (packCons first_2050 (packCons first_2052 (packCons first_2056 (packCons first_2064 (packCons first_2080 (packCons first_2112 (packCons first_2176 (packCons first_2304 (packCons first_2560 (packCons first_3072 (packCons first_4097 (packCons first_4098 (packCons first_4100 (packCons first_4104 (packCons first_4112 (packCons first_4128 (packCons first_4160 (packCons first_4224 (packCons first_4352 (packCons first_4608 (packCons first_5120 (packCons first_6144 (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact geometric_cores (List.all_eq_true.mp checked) size wide few

end Erdos132.ThirteenGeometricCores
#print axioms Erdos132.ThirteenGeometricCores.unconditional_cores
