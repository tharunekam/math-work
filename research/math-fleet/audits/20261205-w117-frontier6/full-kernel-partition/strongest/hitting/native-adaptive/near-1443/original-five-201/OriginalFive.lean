import CanonicalCase1443Choice186Original
import CanonicalCase1443Choice276Original
import CanonicalCase1443Choice1Original
namespace Green17Bridge.OriginalFive201
open Green17Bridge.Historical

def fiveRedGuard : List (Literal Nat) := [(200,true),(221,true),(224,true),(228,true),(258,true)]

theorem excludesFive : ExcludesCube counterexampleCNF fiveRedGuard := by
  intro f hf hm
  have h201 : f 200 = true := hm (200,true) (by decide +kernel)
  have h222 : f 221 = true := hm (221,true) (by decide +kernel)
  have h225 : f 224 = true := hm (224,true) (by decide +kernel)
  have h229 : f 228 = true := hm (228,true) (by decide +kernel)
  have h259 : f 258 = true := hm (258,true) (by decide +kernel)
  cases h186 : f 185 with
  | true =>
    apply GreenHitting.CanonicalCase1443Choice186.signedOriginal f hf
    intro l h
    simp only [GreenHitting.CanonicalCase1443Choice186.sourceGuard, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  | false =>
    cases h276 : f 275 with
    | true =>
      apply GreenHitting.CanonicalCase1443Choice276.signedOriginal f hf
      intro l h
      simp only [GreenHitting.CanonicalCase1443Choice276.sourceGuard, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    | false =>
      apply GreenHitting.CanonicalCase1443Choice1.signedOriginal f hf
      intro l h
      simp only [GreenHitting.CanonicalCase1443Choice1.sourceGuard, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption

end Green17Bridge.OriginalFive201
#print axioms Green17Bridge.OriginalFive201.excludesFive
