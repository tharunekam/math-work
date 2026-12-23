import E19ArbitraryHole
import E19HolePaletteLower
import E19ExactPaletteTable

namespace E19PhysicalTwelve
open E19Certificate E19MappedFamily E19ArbitraryHole

theorem enlarge {L : Family} {small large : Nat} (le : small ≤ large)
    (colored : Proper small L) : Proper large L := by
  obtain ⟨c,proper⟩ := colored
  refine ⟨fun a => ⟨(c a).val,(c a).isLt.trans_le le⟩,?_⟩
  intro a b ne overlap same
  exact proper a b ne overlap (Fin.ext (congrArg (Fin.val : Fin large → Nat) same))

/-- An archived twelve-color certificate is optimal for every represented
physical family satisfying pair coverage and the support bound. -/
theorem palette_iff {L : Family} {source : List Nat} (row : List Nat × Nat)
    (asMasks : large L = decoded source) (geometry : E19Unordered.Equivalent 12 source row.1)
    (checked : E19Packed.good 12 row = true)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ a ∈ L, i ∈ a ∧ j ∈ a)
    (support : ((large L).biUnion id).card ≤ 12) (k : Nat) :
    Proper k L ↔ 12 ≤ k := by
  constructor
  · rintro ⟨c,proper⟩
    exact E19HolePaletteLower.from_support L pairs support c proper
  · intro le
    obtain ⟨e,_,form⟩ := transport geometry
    have upper : Proper 12 L := E19ExactPaletteTable.color_of_packed (by decide) row checked
      e.toEmbedding (by rw [asMasks]; exact form) minimum linear
    exact enlarge le upper

/-- If the physical hypotheses exclude the first two palette verdicts, a
twelve-color table for the third determines the chromatic index exactly. -/
theorem critical_palette_iff {L : Family} {source : List Nat}
    (asMasks : large L = decoded source) (bounded : ∀ m ∈ source, m < 2^12)
    (support : ((large L).biUnion id).card = 12)
    (critical : ¬ Proper 5 (large L)) (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ a ∈ L, i ∈ a ∧ j ∈ a)
    (certificate : E19PaletteTransport.Missing 12 source ∨ E19PaletteTransport.Colorable 5 source ∨
      ∃ target code, E19Unordered.Equivalent 12 source target ∧ E19Packed.good 12 (target,code) = true)
    (k : Nat) : Proper k L ↔ 12 ≤ k := by
  rcases certificate with small | five | ⟨target,code,equiv,ok⟩
  · have bound := E19PhysicalPalette.support_le_eleven asMasks bounded small
    omega
  · exact False.elim (critical (E19PhysicalPalette.five_on_blocks asMasks five))
  · exact palette_iff (target,code) asMasks equiv ok minimum linear pairs support.le k

end E19PhysicalTwelve
#print axioms E19PhysicalTwelve.enlarge
#print axioms E19PhysicalTwelve.palette_iff
#print axioms E19PhysicalTwelve.critical_palette_iff
