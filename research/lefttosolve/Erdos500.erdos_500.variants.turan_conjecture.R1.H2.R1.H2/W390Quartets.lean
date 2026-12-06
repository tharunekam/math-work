import W390PivotCount
import W390Landmark
import W390SingleFour

/-! The actual bad-pivot sum is bounded by the number of induced one-edge four-sets. -/

namespace W390Quartets

variable {V : Type*} [Fintype V] [DecidableEq V]

def color (G : Finset (Finset V)) (a b c : V) : Bool := decide (({a,b,c} : Finset V) ∈ G)

def weight (G : Finset (Finset V)) (a b c d : V) : ℕ :=
  (color G a b d).toNat + (color G a c d).toNat + (color G b c d).toNat

omit [Fintype V] in
theorem color_bit (G : Finset (Finset V)) (a b c : V) :
    (color G a b c).toNat = (W390FaceLaw.bit G a b c : ℕ) := by
  by_cases h : ({a,b,c} : Finset V) ∈ G <;> simp [color, W390FaceLaw.bit, h]

omit [Fintype V] in
theorem weight_le_three (G : Finset (Finset V)) (a b c d : V) : weight G a b c d ≤ 3 := by
  unfold weight
  cases color G a b d <;> cases color G a c d <;> cases color G b c d <;> decide

omit [Fintype V] in
theorem shared_symmetric (G : Finset (Finset V)) (a b c d : V) :
    (color G a c d).toNat + (color G b c d).toNat =
      (color G a d c).toNat + (color G b d c).toNat := by
  simp only [color_bit]
  rw [W390FaceLaw.bit_swap G a c d, W390FaceLaw.bit_swap G b c d]

theorem bad_pivot_witness (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    {a b c d : V} (h : d ∈ W390Landmark.badPivots (color G a b) (weight G a b) c) :
    ∃ S ∈ W390Clone.violations G, S ⊆ Finset.univ.image (![a,b,c,d] : Fin 4 → V) := by
  classical
  let f : Fin 4 → V := ![a,b,c,d]
  by_contra noBad
  have clean : W390Clone.CleanOn G (Finset.univ.image f) := by
    intro S hsub hs
    have hnot : S ∉ W390Clone.violations G := fun hv => noBad ⟨S,hv,hsub⟩
    exact ⟨fun h1 => hnot ((W390Clone.mem_violations G S).mpr ⟨hs, Or.inl h1⟩),
      fun h4 => hnot ((W390Clone.mem_violations G S).mpr ⟨hs, Or.inr h4⟩)⟩
  have hlaw := W390FaceLaw.law_of_clean_samples G hG (Finset.univ.image f) clean f
    (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) 0 1 2 3
  change W390SplitLink.Legal ((W390FaceLaw.bit G a b c : ℕ) + W390FaceLaw.bit G a b d +
    W390FaceLaw.bit G a c d + W390FaceLaw.bit G b c d) at hlaw
  obtain ⟨h1,h4⟩ := hlaw
  have contra := (Finset.mem_filter.mp h).2
  change weight G a b c d + (color G a b c).toNat = 1 ∨
    weight G a b c d + (color G a b c).toNat = 4 at contra
  simp only [weight, color_bit] at contra
  omega

/-- Summing the actual forbidden extensions over a,b,c costs a fixed factor. Each
ordered offending tuple covers a genuine four-set, even in the repeated-slot model. -/
theorem sum_bad_pivots_le {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hfree : ¬ G.ContainsCompleteHypergraph 3 4) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (W390Landmark.badPivots (color G a b) (weight G a b) c).card) ≤
    256 * (W390.singleFour G).card := by
  classical
  let Q := (Finset.univ : Finset (Fin n)).sigma (fun a =>
    (Finset.univ : Finset (Fin n)).sigma (fun b =>
      (Finset.univ : Finset (Fin n)).sigma (fun c =>
        W390Landmark.badPivots (color G a b) (weight G a b) c)))
  let pack : ((a : Fin n) × (_b : Fin n) × (_c : Fin n) × Fin n) → (Fin 4 → Fin n) :=
    fun t => ![t.1,t.2.1,t.2.2.1,t.2.2.2]
  have inj : Function.Injective pack := by
    rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
    have h0 : a = a' := congrFun h 0
    have h1 : b = b' := congrFun h 1
    have h2 : c = c' := congrFun h 2
    have h3 : d = d' := congrFun h 3
    subst a'; subst b'; subst c'; subst d'; rfl
  have maps : Q.image pack ⊆ (W390Clone.violations G).biUnion (W390Packing.coveringMaps (Fin 4)) := by
    intro f hf
    obtain ⟨⟨a,b,c,d⟩, hq, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨S, hs, hsub⟩ := bad_pivot_witness G hG
      (a := a) (b := b) (c := c) (d := d)
      (by simpa [Q] using hq)
    refine Finset.mem_biUnion.mpr ⟨S, hs, Finset.mem_filter.mpr ⟨?_, hsub⟩⟩
    let : DecidableEq (Fin 4) := fun a b => Classical.propDecidable (a = b)
    exact Finset.mem_univ _
  have bound := (Finset.card_le_card maps).trans
    (W390Packing.four_set_union_bound (U := Fin 4) (W390Clone.violations G)
      (fun S hs => ((W390Clone.mem_violations G S).mp hs).1))
  rw [Finset.card_image_of_injective _ inj, W390Packing.violations_eq_singleFour G hG hfree] at bound
  simpa [Q, Finset.card_sigma, Nat.mul_comm] using bound

end W390Quartets
