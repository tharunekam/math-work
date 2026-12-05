import OddRareMass
import ScarceColourCover

namespace Erdos132.OddScarceCore

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

/-- Removing at most k endpoints of a distance class leaves a prescribed
number of original sites while losing the class everywhere on the subset. -/
theorem erase_sparse_colour {A : Finset Plane} {d : ℝ} {k n : ℕ}
    (realized : d ∈ spectrum A) (cheap : pairMultiplicity A d ≤ k) (room : n+k ≤ A.card) :
    ∃ B ⊆ A, B.card = n ∧ d ∉ spectrum B ∧ (spectrum B).card < (spectrum A).card := by
  classical
  obtain ⟨C,sub,budget,free,_⟩ := Erdos132.ScarceColourCover.cover A d 0
  have partition := card_sdiff_add_card_eq_card sub
  obtain ⟨B,inside,size⟩ := exists_subset_card_eq (s := A \ C) (n := n) (by omega)
  have original : B ⊆ A := inside.trans sdiff_subset
  have mono {S T : Finset Plane} (inc : S ⊆ T) : spectrum S ⊆ spectrum T := by
    intro t ht
    obtain ⟨⟨x,y⟩,edge,value⟩ := mem_image.mp ht
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨inc hx,inc hy,ne⟩,value⟩
  have absent : d ∉ spectrum B := fun hd => free (mono inside hd)
  have smaller : spectrum B ⊆ (spectrum A).erase d := by
    intro t ht
    exact mem_erase.mpr ⟨fun eq => absent (eq ▸ ht),mono original ht⟩
  have card := card_le_card smaller
  rw [card_erase_of_mem realized] at card
  have positive := card_pos.mpr ⟨d,realized⟩
  exact ⟨B,original,size,absent,by omega⟩

/-- With two rare colours at the critical odd spectrum, a single deletion set
gives an explicit large subconfiguration with at most m distances. -/
theorem odd_core {A : Finset Plane} {m : ℕ} (hm : 1 ≤ m) (size : A.card = 2*m+1)
    (wide : m+1 ≤ (spectrum A).card) (few : (rareDistances A).card ≤ 2) :
    ∃ B ⊆ A, B.card = 2*m+1-(m+2)/2 ∧ (spectrum B).card ≤ m := by
  classical
  obtain ⟨levels,_,_⟩ := Erdos132.FrequencyBudget.odd_rare_mass A m hm size wide few
  obtain ⟨d,rare,cost⟩ := Erdos132.FrequencyBudget.odd_sparse_distance A m hm size wide few
  have realized : d ∈ spectrum A := (mem_filter.mp rare).1
  obtain ⟨B,sub,card,_,cut⟩ := erase_sparse_colour (A := A) (n := 2*m+1-(m+2)/2)
    realized cost (by omega)
  change (spectrum A).card = m+1 at levels
  exact ⟨B,sub,card,by omega⟩

/-- No vertex has two distinct neighbours of the specified colour. -/
def MatchingOn (A : Finset Plane) (d : ℝ) : Prop :=
  ∀ v ∈ A, ∀ x ∈ A, ∀ y ∈ A, v ≠ x → v ≠ y → dist v x = d → dist v y = d → x = y

/-- The thirteen-site critical case has a ten-site, at-most-six-distance
core, or its two rare colours are both four-edge matchings. -/
theorem thirteen_dichotomy {A : Finset Plane} (size : A.card = 13)
    (wide : 7 ≤ (spectrum A).card) (few : (rareDistances A).card ≤ 2) :
    (∃ B ⊆ A, B.card = 10 ∧ (spectrum B).card ≤ 6) ∨
    ∃ a b : ℝ, a ≠ b ∧ rareDistances A = {a,b} ∧
      pairMultiplicity A a = 4 ∧ pairMultiplicity A b = 4 ∧ MatchingOn A a ∧ MatchingOn A b := by
  classical
  by_cases core : ∃ B ⊆ A, B.card = 10 ∧ (spectrum B).card ≤ 6
  · exact Or.inl core
  right
  obtain ⟨levels,two,total⟩ := Erdos132.FrequencyBudget.odd_rare_mass A 6 (by decide) size wide few
  change (spectrum A).card = 7 at levels
  obtain ⟨a,b,ne,pair⟩ := Finset.card_eq_two.mp two
  have minimum {t : ℝ} (ht : t ∈ rareDistances A) : 4 ≤ pairMultiplicity A t := by
    by_contra! low
    exact core (Erdos132.ScarceColourCover.ten_core_of_scarce size levels.le
      ((mem_filter.mp ht).1) (by omega))
  have matching {t : ℝ} (ht : t ∈ rareDistances A) (mass : pairMultiplicity A t ≤ 4) :
      MatchingOn A t := by
    intro v hv x hx y hy vx vy dx dy
    by_contra xy
    exact core (Erdos132.ScarceColourCover.ten_core_of_incident size levels.le
      ((mem_filter.mp ht).1) mass hv hx hy xy vx vy dx dy)
  have ha : a ∈ rareDistances A := by rw [pair]; simp
  have hb : b ∈ rareDistances A := by rw [pair]; simp
  have mina := minimum ha
  have minb := minimum hb
  rw [pair] at total
  simp [ne] at total
  have ac : pairMultiplicity A a = 4 := by omega
  have bc : pairMultiplicity A b = 4 := by omega
  exact ⟨a,b,ne,pair,ac,bc,matching ha ac.le,matching hb bc.le⟩

end Erdos132.OddScarceCore

#print axioms Erdos132.OddScarceCore.erase_sparse_colour
#print axioms Erdos132.OddScarceCore.odd_core
#print axioms Erdos132.OddScarceCore.thirteen_dichotomy
