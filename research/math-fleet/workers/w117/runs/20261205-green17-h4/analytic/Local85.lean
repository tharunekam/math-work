import Local73
import TwoRows

/-! Six red points in 85 consecutive cells and the resulting late-red bound for H4. -/

namespace Green17TwoRows
open Green17Dyadic Green17FourBlocks

theorem six_in_85 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (lim : s+85 ≤ 278) : 6 ≤ (localRed r s 85).card := by
  have pick (a : Nat) (ha : a+16 < 73) :
      ∃ j : Fin 17, r (Fin.ofNat 278 (s+(a+j.val))) = true := by
    obtain ⟨j, hj⟩ := hits r hb (s+a) 1 (by decide) (by omega)
    exact ⟨j, by simpa [Nat.add_assoc] using hj⟩
  obtain ⟨x, hx⟩ := pick 0 (by decide)
  obtain ⟨b, hy⟩ := pick 17 (by decide)
  obtain ⟨c, hz⟩ := pick 34 (by decide)
  obtain ⟨e, hw⟩ := pick 51 (by decide)
  simp only [Nat.zero_add] at hx
  let y := 17+b.val
  let z := 34+c.val
  let w := 51+e.val
  have hxy : x.val < y := by dsimp [y]; omega
  have hyz : y < z := by dsimp [y,z]; omega
  have hzw : z < w := by dsimp [z,w]; omega
  have hw85 : w < 85 := by dsimp [w]; omega
  rcases certified x b c e with hp | row
  · have no := noTriple r hr s
    exact False.elim (hp.elim (no x.val y z hxy (by omega) hx hy hz)
      (fun h => h.elim (no x.val y w hxy (by omega) hx hy hw)
        (fun h => h.elim (no x.val z w (by omega) (by omega) hx hz hw)
          (no y z w hyz (by omega) hy hz hw))))
  obtain ⟨q, ⟨hd, ha, he, hbnd, apart⟩, h₁, h₂, h₃, h₄⟩ := row
  simp only [clearBoth, Bool.and_eq_true] at h₁ h₂ h₃ h₄
  obtain ⟨j, hj⟩ := hits r hb (s+q.a) q.d hd (by omega)
  obtain ⟨k, hk⟩ := hits r hb (s+q.b) q.e he (by omega)
  let u := q.a+j.val*q.d
  let v := q.b+k.val*q.e
  have hu : r (Fin.ofNat 278 (s+u)) = true := by simpa [u,Nat.add_assoc] using hj
  have hv : r (Fin.ofNat 278 (s+v)) = true := by simpa [v,Nat.add_assoc] using hk
  have hu85 : u < 85 := by
    have hle := Nat.mul_le_mul_right q.d (show j.val ≤ 16 by omega)
    dsimp [u]; omega
  have hv85 : v < 85 := by
    have hle := Nat.mul_le_mul_right q.e (show k.val ≤ 16 by omega)
    dsimp [v]; omega
  have huv : u ≠ v := apart j k
  have ux : u ≠ x.val := misses_ne _ _ _ h₁.1 j
  have uy : u ≠ y := misses_ne _ _ _ h₂.1 j
  have uz : u ≠ z := misses_ne _ _ _ h₃.1 j
  have uw : u ≠ w := misses_ne _ _ _ h₄.1 j
  have vx : v ≠ x.val := misses_ne _ _ _ h₁.2 k
  have vy : v ≠ y := misses_ne _ _ _ h₂.2 k
  have vz : v ≠ z := misses_ne _ _ _ h₃.2 k
  have vw : v ≠ w := misses_ne _ _ _ h₄.2 k
  let off : Fin 6 → Nat := ![x.val,y,z,w,u,v]
  have off_bound (i : Fin 6) : off i < 85 := by
    fin_cases i <;> simp [off] <;> omega
  have off_red (i : Fin 6) : r (Fin.ofNat 278 (s+off i)) = true := by
    fin_cases i <;> first | exact hx | exact hy | exact hz | exact hw | exact hu | exact hv
  have inj : Function.Injective off := by
    intro i j heq
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [off] at heq; omega)
  let mark (i : Fin 6) : Fin 278 := ⟨s+off i, by have := off_bound i; omega⟩
  have card := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := localRed r s 85) mark (by
      intro i _
      have bound := off_bound i
      have modEq : (Fin.ofNat 278 (s+off i)) = mark i :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have col := off_red i
      rw [modEq] at col
      simp only [localRed, redPoints, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨col, by dsimp [mark]; omega, by dsimp [mark]; omega⟩)
    (by
      intro i _ j _ eqn
      apply inj
      have ev := congrArg Fin.val eqn
      change s+off i = s+off j at ev
      omega)
  simpa using card

theorem nineteen_before_272 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    19 ≤ (localRed r 0 272).card := by
  have h₁ := six_in_85 r hr hb 0 (by decide)
  have h₂ := six_in_85 r hr hb 85 (by decide)
  have h₃ := six_in_85 r hr hb 170 (by decide)
  have h₄ := one_in_17 r hb 255 (by decide)
  have a := append_card r 0 85 85
  have b := append_card r 0 170 85
  have c := append_card r 0 255 17
  norm_num at a b c
  omega

theorem nineteen (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    19 ≤ (redPoints r).card :=
  le_trans (nineteen_before_272 r hr hb) (Finset.card_le_card (Finset.filter_subset _ _))

theorem twenty_of_late_red (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (k : Fin 278) (hpos : 272 ≤ k.val) (hk : r k = true) : 20 ≤ (redPoints r).card := by
  let s := localRed r 0 272
  have lower : 19 ≤ s.card := nineteen_before_272 r hr hb
  have outside : k ∉ s := by
    intro hm; have := (Finset.mem_filter.mp hm).2.2; omega
  have sub : insert k s ⊆ redPoints r := by
    apply Finset.insert_subset
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    · exact Finset.filter_subset _ _
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem outside] at h
  omega

#print axioms six_in_85
#print axioms nineteen_before_272
#print axioms twenty_of_late_red
end Green17TwoRows
