import TwoRows

/-! The 85-cell certificate applied to the exact finite arithmetic-progression predicates. -/

namespace Green17Band85
open Green17TwoRows

abbrev RedFree (r : Fin 278 → Bool) :=
  ∀ a d : Fin 278, 0 < d.val → a.val + 2*d.val < 278 →
    ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val+t.val*d.val)) = true
abbrev BlueFree (r : Fin 278 → Bool) :=
  ∀ a d : Fin 278, 0 < d.val → a.val + 16*d.val < 278 →
    ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val+t.val*d.val)) = false
abbrev red (r : Fin 278 → Bool) (s a : Nat) := r (Fin.ofNat 278 (s+a)) = true

private theorem hit (r : Fin 278 → Bool) (hb : BlueFree r) (s a d : Nat)
    (pos : 0 < d) (lim : s+a+16*d < 278) :
    ∃ j : Fin 17, red r s (a+j.val*d) := by
  apply Classical.byContradiction
  intro hn
  apply hb ⟨s+a, by omega⟩ ⟨d, by omega⟩ pos lim
  intro j
  change r (Fin.ofNat 278 (s+a+j.val*d)) = false
  rw [Nat.add_assoc]
  cases hj : r (Fin.ofNat 278 (s+(a+j.val*d))) with
  | false => rfl
  | true => exact False.elim (hn ⟨j,hj⟩)

private theorem no_ap (r : Fin 278 → Bool) (hr : RedFree r) (s x y z : Nat)
    (xy : x<y) (lim : s+z<278) (hx : red r s x) (hy : red r s y) (hz : red r s z)
    (h : x+z=2*y) : False := by
  have arith : s+x + 2*(y-x) = s+z := by omega
  apply hr ⟨s+x, by omega⟩ ⟨y-x, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  intro t
  have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  change r (Fin.ofNat 278 (s+x+t.val*(y-x))) = true
  rcases ht with h0 | h1 | h2
  · simpa [h0] using hx
  · rw [h1,show s+x+1*(y-x) = s+y by omega]; exact hy
  · rw [h2, arith]; exact hz

private theorem unequal (a d x : Nat) (j : Fin 17) (h : misses a d x = true) :
    a+j.val*d ≠ x := by
  intro eqn
  subst x
  have hle := Nat.mul_le_mul_right d (show j.val ≤ 16 by omega)
  have hmod := Nat.add_mul_mod_self_right a j.val d
  simp only [misses, decide_eq_true_eq] at h
  omega

/-- The four slot offsets plus two distinct new positions witness six red cells. -/
theorem six_witnesses (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (lim : s+85 ≤ 278) :
    ∃ x y z w : Fin 17, ∃ u v : Nat,
      red r s x.val ∧ red r s (17+y.val) ∧ red r s (34+z.val) ∧ red r s (51+w.val) ∧
      red r s u ∧ red r s v ∧ u<85 ∧ v<85 ∧ u ≠ v ∧
      u ≠ x.val ∧ u ≠ 17+y.val ∧ u ≠ 34+z.val ∧ u ≠ 51+w.val ∧
      v ≠ x.val ∧ v ≠ 17+y.val ∧ v ≠ 34+z.val ∧ v ≠ 51+w.val := by
  have pick (a : Nat) (ha : a+16<85) : ∃ j : Fin 17, red r s (a+j.val) := by
    obtain ⟨j,hj⟩ := hit r hb s a 1 (by decide) (by omega)
    exact ⟨j, by simpa using hj⟩
  obtain ⟨x,hx⟩ := pick 0 (by decide)
  obtain ⟨y,hy⟩ := pick 17 (by decide)
  obtain ⟨z,hz⟩ := pick 34 (by decide)
  obtain ⟨w,hw⟩ := pick 51 (by decide)
  simp only [Nat.zero_add] at hx
  rcases certified x y z w with bad | fresh
  · rcases bad with h | h | h | h
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hy hz h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hy hw h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hx hz hw h)
    · exact False.elim (no_ap r hr s _ _ _ (by omega) (by omega) hy hz hw h)
  obtain ⟨q, ⟨hd,ha,he,hb',apart⟩, c₀,c₁,c₂,c₃⟩ := fresh
  simp only [clearBoth, Bool.and_eq_true] at c₀ c₁ c₂ c₃
  obtain ⟨j,hj⟩ := hit r hb s q.a q.d hd (by omega)
  obtain ⟨k,hk⟩ := hit r hb s q.b q.e he (by omega)
  have ju := Nat.mul_le_mul_right q.d (show j.val ≤ 16 by omega)
  have kv := Nat.mul_le_mul_right q.e (show k.val ≤ 16 by omega)
  exact ⟨x,y,z,w,_,_,hx,hy,hz,hw,hj,hk,by omega,by omega,apart j k,
    unequal _ _ _ j c₀.1, unequal _ _ _ j c₁.1, unequal _ _ _ j c₂.1, unequal _ _ _ j c₃.1,
    unequal _ _ _ k c₀.2, unequal _ _ _ k c₁.2, unequal _ _ _ k c₂.2, unequal _ _ _ k c₃.2⟩

#print axioms six_witnesses
end Green17Band85
