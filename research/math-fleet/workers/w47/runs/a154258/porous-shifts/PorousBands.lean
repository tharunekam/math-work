module

prelude
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Perm
public import Init.Data.Nat.Lemmas
public import Init.Omega
import Init.ByCases
import Init.RCases

@[expose] public section
namespace A154258.Porosity

theorem missing_index (xs : List Nat) : ∃ j < xs.length+1, j ∉ xs := by
  by_cases h : ∃ j < xs.length+1, j ∉ xs
  · exact h
  · have sub : List.range (xs.length+1) ⊆ xs := by
      intro j hj
      by_cases hx : j ∈ xs
      · exact hx
      · exact False.elim (h ⟨j,List.mem_range.mp hj,hx⟩)
    have hu : (List.range (xs.length+1)).Nodup := by apply List.nodup_range
    have contradiction := hu.length_le_of_subset sub
    simp only [List.length_range] at contradiction
    omega

/-- If K closed integer bands of width W contain all designated shifts in a
window of length at least 4W(K+1), a closed subinterval of length 2W avoids
every designated shift. On its upper half every additive complement to a
designated shift is strictly larger than W. -/
theorem extract_gap (S : Nat → Prop) (Y H W : Nat) (bands : List Nat)
    (hW : 0 < W) (room : (bands.length+1)*(4*W) ≤ H)
    (cover : ∀ s, Y ≤ s → s ≤ Y+H → S s → ∃ b ∈ bands, b ≤ s ∧ s ≤ b+W) :
    ∃ v, Y ≤ v ∧ v+2*W ≤ Y+H ∧
      (∀ s, v ≤ s → s ≤ v+2*W → ¬ S s) ∧
      ∀ n, v+W ≤ n → n ≤ v+2*W → ∀ s p, S s → s+p=n → W < p := by
  let D := 4*W
  let index := fun b : Nat => (b+W-Y)/D
  obtain ⟨j,hj,hfree⟩ := missing_index (bands.map index)
  rw [List.length_map] at hj
  let v := Y+j*D
  have hY : Y ≤ v := Nat.le_add_right _ _
  have hfit : (j+1)*D ≤ H := Nat.le_trans (Nat.mul_le_mul_right D hj) room
  rw [Nat.succ_mul] at hfit
  have hlen : v+2*W ≤ Y+H := by dsimp [v]; dsimp [D] at hfit ⊢; omega
  have blank : ∀ s, v ≤ s → s ≤ v+2*W → ¬ S s := by
    intro s hs hsl hS
    obtain ⟨b,hb,hbs,hsb⟩ := cover s (Nat.le_trans hY hs) (Nat.le_trans hsl hlen) hS
    have hi : index b = j := by
      apply Nat.div_eq_of_lt_le
      · dsimp [v] at hs
        omega
      · rw [Nat.succ_mul]
        dsimp [v] at hsl
        dsimp [D] at hsl ⊢
        omega
    exact hfree (List.mem_map.mpr ⟨b,hb,hi⟩)
  refine ⟨v,hY,hlen,blank,?_⟩
  intro n hn hlo s p hS he
  by_cases hp : W < p
  · exact hp
  · exact False.elim (blank s (by omega) (by omega) hS)

end A154258.Porosity

#print axioms A154258.Porosity.missing_index
#print axioms A154258.Porosity.extract_gap
