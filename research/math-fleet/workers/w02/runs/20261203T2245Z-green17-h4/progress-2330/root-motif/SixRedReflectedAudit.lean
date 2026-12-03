import Mathlib.Tactic

/- A conditional arithmetic lemma only; this file does not prove Green17 H4. -/
namespace Green17Motif

theorem no_six_red_reflected (f : ℕ → Bool)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 278 →
      ¬ (f a = true ∧ f (a + d) = true ∧ f (a + 2 * d) = true))
    (hb : ∀ a d : ℕ, 0 < d → a + 16 * d < 278 →
      ¬ ∀ t : Fin 17, f (a + t.val * d) = false)
    (a h : ℕ) (hh : 0 < h) (hbound : a + 48 * h < 278)
    (r14 : f (a + 14 * h) = true) (r17 : f (a + 17 * h) = true)
    (r19 : f (a + 19 * h) = true) (r26 : f (a + 26 * h) = true)
    (r28 : f (a + 28 * h) = true) (r31 : f (a + 31 * h) = true) : False := by
  have ht (x d : ℕ) (hd : 0 < d) (hx : x + 2 * d ≤ 48) :
      ¬ (f (a + x * h) = true ∧ f (a + (x + d) * h) = true ∧
        f (a + (x + 2 * d) * h) = true) := by
    have hsmall : a + x * h + 2 * (d * h) < 278 := calc
      a + x * h + 2 * (d * h) = a + (x + 2 * d) * h := by ring
      _ ≤ a + 48 * h := Nat.add_le_add_left (Nat.mul_le_mul_right h hx) a
      _ < 278 := hbound
    have hn := hr (a + x * h) (d * h) (Nat.mul_pos hd hh) hsmall
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using hn
  have b0 : f (a + 0 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 0 14 (by decide) (by decide) ⟨hc, r14, r28⟩
  have b3 : f (a + 3 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 3 14 (by decide) (by decide) ⟨hc, r17, r31⟩
  have b6 : f (a + 6 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 6 11 (by decide) (by decide) ⟨hc, r17, r28⟩
  have b9 : f (a + 9 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 9 5 (by decide) (by decide) ⟨hc, r14, r19⟩
  have b12 : f (a + 12 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 12 7 (by decide) (by decide) ⟨hc, r19, r26⟩
  have b15 : f (a + 15 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 15 2 (by decide) (by decide) ⟨hc, r17, r19⟩
  have b18 : f (a + 18 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 17 1 (by decide) (by decide) ⟨r17, hc, r19⟩
  have b21 : f (a + 21 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 21 5 (by decide) (by decide) ⟨hc, r26, r31⟩
  have b24 : f (a + 24 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 17 7 (by decide) (by decide) ⟨r17, hc, r31⟩
  have b27 : f (a + 27 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 26 1 (by decide) (by decide) ⟨r26, hc, r28⟩
  have b30 : f (a + 30 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 26 2 (by decide) (by decide) ⟨r26, r28, hc⟩
  have b33 : f (a + 33 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 19 7 (by decide) (by decide) ⟨r19, r26, hc⟩
  have b36 : f (a + 36 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 26 5 (by decide) (by decide) ⟨r26, r31, hc⟩
  have b39 : f (a + 39 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 17 11 (by decide) (by decide) ⟨r17, r28, hc⟩
  have b42 : f (a + 42 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 14 14 (by decide) (by decide) ⟨r14, r28, hc⟩
  have b45 : f (a + 45 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 17 14 (by decide) (by decide) ⟨r17, r31, hc⟩
  have b48 : f (a + 48 * h) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact ht 14 17 (by decide) (by decide) ⟨r14, r31, hc⟩
  apply hb a (3 * h) (by omega) (by omega)
  intro t
  fin_cases t
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b0
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b3
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b6
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b9
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b12
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b15
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b18
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b21
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b24
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b27
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b30
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b33
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b36
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b39
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b42
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b45
  · simpa only [Fin.val_mk, ← Nat.mul_assoc] using b48

theorem no_six_red_reflected_fin (r : Fin 278 → Bool)
    (hr : ∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true)
    (hb : ∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false)
    (a h : ℕ) (hh : 0 < h) (hbound : a + 48 * h < 278)
    (hred : ∀ q ∈ ([14, 17, 19, 26, 28, 31] : List ℕ),
      r (Fin.ofNat 278 (a + q * h)) = true) : False := by
  let f (i : ℕ) := r (Fin.ofNat 278 i)
  have htrip : ∀ a d : ℕ, 0 < d → a + 2 * d < 278 →
      ¬ (f a = true ∧ f (a + d) = true ∧ f (a + 2 * d) = true) := by
    intro s d hd he h
    apply hr ⟨s, by omega⟩ ⟨d, by omega⟩ hd he
    intro t
    fin_cases t
    · simpa [f] using h.1
    · simpa [f] using h.2.1
    · simpa [f] using h.2.2
  have hblue : ∀ a d : ℕ, 0 < d → a + 16 * d < 278 →
      ¬ ∀ t : Fin 17, f (a + t.val * d) = false := by
    intro s d hd he
    exact hb ⟨s, by omega⟩ ⟨d, by omega⟩ hd he
  exact no_six_red_reflected f htrip hblue a h hh hbound
    (hred 14 (by decide)) (hred 17 (by decide)) (hred 19 (by decide))
    (hred 26 (by decide)) (hred 28 (by decide)) (hred 31 (by decide))

end Green17Motif

#print axioms Green17Motif.no_six_red_reflected
#print axioms Green17Motif.no_six_red_reflected_fin
