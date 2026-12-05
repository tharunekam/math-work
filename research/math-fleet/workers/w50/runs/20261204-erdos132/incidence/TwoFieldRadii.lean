import SubfieldCuts
import CollinearRare
import Mathlib.Tactic.FieldSimp

namespace Erdos132.TwoFieldRadii

open Erdos132.PlanarGram Erdos132.SubfieldCuts Finset
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

def Scaled (K : Subfield ℝ) (s v : ℝ) : Prop := ∃ k ∈ K, v = s*k

theorem radius_scale {s : ℝ} (hs : s ≠ 0) (x y z : ℝ) :
    squaredCircumradius (s*x) (s*y) (s*z) = s*squaredCircumradius x y z := by
  have den : denominator (s*x) (s*y) (s*z) = s^2*denominator x y z := by
    unfold denominator
    ring
  unfold squaredCircumradius
  rw [den]
  by_cases h : denominator x y z = 0
  · simp [h]
  · field_simp [hs,h] <;> ring

theorem radius_in_scaled (K : Subfield ℝ) {s x y z : ℝ} (hs : s ≠ 0)
    (hx : Scaled K s x) (hy : Scaled K s y) (hz : Scaled K s z) :
    Scaled K s (squaredCircumradius x y z) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨w,hw,rfl⟩ := hz
  exact ⟨_,squaredCircumradius_mem K hu hv hw,radius_scale hs u v w⟩

/-- Each same-colour squared chord may lie in its own scalar multiple of K.
A realised distance outside both multiples is rare in the complete configuration. -/
theorem external_rare (K : Subfield ℝ) (A : Finset Plane) (tag : Plane → Bool)
    (scale : Bool → ℝ) (hs : ∀ t, scale t ≠ 0)
    (chords : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → Scaled K (scale (tag x)) (sqDist x y))
    (d : ℝ) (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (out : ∀ t, ¬Scaled K (scale t) (d^2)) : d ∈ rareDistances A := by
  classical
  refine mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,?_⟩
  apply excluded_length_rare_bound A tag d
  · intro x hx y hy hxy e
    exact out (tag x) (e ▸ chords x hx y hy hxy)
  · intro a ha b hb c hc hab hac _ _ _ e
    apply out (tag a)
    rw [e]
    apply radius_in_scaled K (hs (tag a)) (chords a ha b hb hab) (chords a ha c hc hac)
    simpa only [hab] using chords b hb c hc (hab.symm.trans hac)

/-- Each good pin distance has at most two witnesses in B and is rare in A.
The good sites may be selected using extra restrictions. -/
theorem good_pin_card (K : Subfield ℝ) (A B G : Finset Plane) (p : Plane)
    (hp : p ∈ A) (pout : p ∉ B) (subB : B ⊆ A) (subG : G ⊆ B)
    (pinned : ∀ z ∈ G, sqDist p z ∉ K)
    (internal : ∀ x ∈ B, ∀ y ∈ B, sqDist x y ∈ K)
    (tag : Plane → Bool) (scale : Bool → ℝ) (hs : ∀ t, scale t ≠ 0)
    (chords : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → Scaled K (scale (tag x)) (sqDist x y))
    (out : ∀ z ∈ G, ∀ t, ¬Scaled K (scale t) (sqDist p z)) :
    G.card ≤ 2*(rareDistances A).card := by
  classical
  let D := G.image (dist p)
  have incl : D ⊆ rareDistances A := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    apply external_rare K A tag scale hs chords
    · have hne : p ≠ z := fun e => pout (e.symm ▸ subG hz)
      exact mem_image.mpr ⟨(p,z),mem_offDiag.mpr ⟨hp,subB (subG hz),hne⟩,rfl⟩
    · exact out z hz
  calc
    G.card = ∑ d ∈ D, (G.filter (fun z => dist p z = d)).card :=
      card_eq_sum_card_fiberwise (fun z hz => mem_image_of_mem _ hz)
    _ ≤ ∑ _d ∈ D, 2 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
      apply (card_le_card (t := B.filter (fun w => sqDist p w = sqDist p z)) ?_).trans
        (external_circle_le_two K B p (sqDist p z) (pinned z hz) internal)
      intro w hw
      obtain ⟨wg,hwe⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨subG wg, congrArg (fun v : ℝ => v^2) hwe⟩
    _ = 2*D.card := by simp [Nat.mul_comm]
    _ ≤ 2*(rareDistances A).card := Nat.mul_le_mul_left _ (card_le_card incl)

end Erdos132.TwoFieldRadii

#print axioms Erdos132.TwoFieldRadii.external_rare
#print axioms Erdos132.TwoFieldRadii.good_pin_card
