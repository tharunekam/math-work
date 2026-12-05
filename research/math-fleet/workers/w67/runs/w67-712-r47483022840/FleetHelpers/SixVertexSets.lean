import FleetHelpers.SixVertex

namespace FleetHelpers.SixVertex

def quadAt (i : Fin 15) : List Nat := quads[i.val]!

private theorem quadAt_mem : ∀ i : Fin 15, quadAt i ∈ quads := by decide

set_option maxRecDepth 100000 in
private theorem small_masks : ∀ e ∈ triples, hitMask e < 2^15 := by decide

set_option maxRecDepth 100000 in
private theorem bit_at_quad : ∀ i : Fin 15, ∀ e ∈ triples,
    (hitMask e).testBit i.val = e.all (fun v => (quadAt i).contains v) := by decide

private theorem bit_fold (ms : List Nat) (c i : Nat) :
    (ms.foldl (· ||| ·) c).testBit i = (c.testBit i || ms.any (fun m => m.testBit i)) := by
  induction ms generalizing c with
  | nil => simp
  | cons m ms ih => simp [ih, Bool.or_assoc]

/-- The covering lower bound in terms of membership of actual vertices,
with the bit-mask representation eliminated from the hypotheses. -/
theorem every_quad_contains_triple_needs_six {chosen : List (List Nat)}
    (hs : chosen.Sublist triples)
    (hcover : ∀ q ∈ quads, ∃ e ∈ chosen, ∀ v ∈ e, v ∈ q) : 6 ≤ chosen.length := by
  apply minimum_cover_lower hs
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (2^15-1).testBit i
  rw [bit_fold, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 15
  · let j : Fin 15 := ⟨i, hi⟩
    obtain ⟨e, he, hsub⟩ := hcover (quadAt j) (quadAt_mem j)
    have hbit : (hitMask e).testBit i = true := by
      apply (bit_at_quad j e (hs.subset he)).trans
      exact List.all_eq_true.mpr fun v hv => by simpa using hsub v hv
    have ha : (chosen.map hitMask).any (fun m => m.testBit i) = true :=
      List.any_eq_true.mpr ⟨hitMask e, List.mem_map.mpr ⟨e, he, rfl⟩, hbit⟩
    simp [hi, ha]
  · have ha : (chosen.map hitMask).any (fun m => m.testBit i) = false := by
      cases h : (chosen.map hitMask).any (fun m => m.testBit i) with
      | false => rfl
      | true =>
        obtain ⟨m, hm, ht⟩ := List.any_eq_true.mp h
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        have hpow : 2^15 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
        have hfalse := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small_masks e (hs.subset he)) hpow)
        simp [hfalse] at ht
    simp [hi, ha]

set_option maxRecDepth 100000 in
theorem six_witness_covers_every_quad :
    sixWitness.Sublist triples ∧ sixWitness.length = 6 ∧
    ∀ q ∈ quads, ∃ e ∈ sixWitness, ∀ v ∈ e, v ∈ q := by decide

end FleetHelpers.SixVertex
