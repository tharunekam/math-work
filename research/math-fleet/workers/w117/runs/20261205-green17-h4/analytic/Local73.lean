import Mathlib.Tactic
import FourBlocks
import Dyadic

/-! Translate the 73-cell certificate to the original arithmetic progressions. -/

namespace Green17FourBlocks
open Green17Dyadic

def localRed (r : Fin 278 → Bool) (s n : Nat) :=
  (redPoints r).filter (fun i => s ≤ i.val ∧ i.val < s+n)

private theorem hits (r : Fin 278 → Bool) (hb : BlueFree r) (a d : Nat)
    (pos : 0 < d) (lim : a + 16*d < 278) :
    ∃ j : Fin 17, r (Fin.ofNat 278 (a+j.val*d)) = true := by
  by_contra! hn
  exact hb ⟨a, by omega⟩ ⟨d, by omega⟩ pos lim hn

private theorem noTriple (r : Fin 278 → Bool) (hr : RedFree r) (s x y z : Nat)
    (hxy : x < y) (lim : s+z < 278)
    (hx : r (Fin.ofNat 278 (s+x)) = true) (hy : r (Fin.ofNat 278 (s+y)) = true)
    (hz : r (Fin.ofNat 278 (s+z)) = true) :
    x+z ≠ 2*y := by
  intro eqn
  have both : s+x+2*(y-x) = s+z := by omega
  apply hr ⟨s+x, by omega⟩ ⟨y-x, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  intro t
  fin_cases t
  · simpa using hx
  · change r (Fin.ofNat 278 (s+x+1*(y-x))) = true
    rwa [show s+x+1*(y-x) = s+y by omega]
  · change r (Fin.ofNat 278 (s+x+2*(y-x))) = true
    rwa [both]

private theorem misses_ne (a d x : Nat) (h : misses a d x = true)
    (j : Fin 17) : a+j.val*d ≠ x := by
  intro eqn
  subst x
  have hj : j.val ≤ 16 := by omega
  have hle := Nat.mul_le_mul_right d hj
  have hmod : (a+j.val*d)%d = a%d := by simp
  simp only [misses, decide_eq_true_eq] at h
  omega

theorem five_in_73 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (lim : s+73 ≤ 278) : 5 ≤ (localRed r s 73).card := by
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
  have hw73 : w < 73 := by dsimp [w]; omega
  have check := certified x b c e
  change (hasTriple x.val y z w || rows.any (fun q =>
    misses q.1 q.2 x.val && misses q.1 q.2 y && misses q.1 q.2 z &&
      misses q.1 q.2 w)) = true at check
  rcases Bool.or_eq_true.mp check with hp | hit
  · simp only [hasTriple, decide_eq_true_eq] at hp
    have no := noTriple r hr s
    exact False.elim (hp.elim (no x.val y z hxy (by omega) hx hy hz)
      (fun h => h.elim (no x.val y w hxy (by omega) hx hy hw)
        (fun h => h.elim (no x.val z w (by omega) (by omega) hx hz hw)
          (no y z w hyz (by omega) hy hz hw))))
  obtain ⟨⟨a,d⟩, hrow, hmiss⟩ := List.any_eq_true.mp hit
  obtain ⟨hd, h73⟩ := rows_valid (a,d) hrow
  change 0 < d at hd
  change a+16*d < 73 at h73
  simp only [Bool.and_eq_true] at hmiss
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hmiss
  obtain ⟨j, hj⟩ := hits r hb (s+a) d hd (by omega)
  let u := a+j.val*d
  have hu : r (Fin.ofNat 278 (s+u)) = true := by simpa [u,Nat.add_assoc] using hj
  have hu73 : u < 73 := by
    have hle := Nat.mul_le_mul_right d (show j.val ≤ 16 by omega)
    dsimp [u]; omega
  have hux : u ≠ x.val := misses_ne _ _ _ h₁ j
  have huy : u ≠ y := misses_ne _ _ _ h₂ j
  have huz : u ≠ z := misses_ne _ _ _ h₃ j
  have huw : u ≠ w := misses_ne _ _ _ h₄ j
  let off : Fin 5 → Nat := ![x.val,y,z,w,u]
  have off_bound (i : Fin 5) : off i < 73 := by
    fin_cases i <;> simp [off] <;> omega
  have off_red (i : Fin 5) : r (Fin.ofNat 278 (s+off i)) = true := by
    fin_cases i <;> first | exact hx | exact hy | exact hz | exact hw | exact hu
  have inj : Function.Injective off := by
    intro i j heq
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [off] at heq; omega)
  let mark (i : Fin 5) : Fin 278 := ⟨s+off i, by have := off_bound i; omega⟩
  have card := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := localRed r s 73) mark (by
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

private theorem append_card (r : Fin 278 → Bool) (s m n : Nat) :
    (localRed r s m).card + (localRed r (s+m) n).card ≤ (localRed r s (m+n)).card := by
  have dis : Disjoint (localRed r s m) (localRed r (s+m) n) := by
    apply Finset.disjoint_left.mpr
    intro i h k
    simp only [localRed, Finset.mem_filter] at h k
    omega
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_union, localRed, Finset.mem_filter] at hi ⊢
  rcases hi with ⟨red,h⟩ | ⟨red,h⟩ <;> exact ⟨red, by omega, by omega⟩

private theorem one_in_17 (r : Fin 278 → Bool) (hb : BlueFree r) (s : Nat)
    (lim : s+17 ≤ 278) : 1 ≤ (localRed r s 17).card := by
  obtain ⟨j,hj⟩ := hits r hb s 1 (by decide) (by omega)
  apply Finset.card_pos.mpr
  refine ⟨Fin.ofNat 278 (s+j.val), ?_⟩
  simp only [localRed, redPoints, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · simpa using hj
  · change s ≤ (s+j.val)%278 ∧ (s+j.val)%278<s+17
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem eighteen_before_270 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    18 ≤ (localRed r 0 270).card := by
  have h₁ := five_in_73 r hr hb 0 (by decide)
  have h₂ := five_in_73 r hr hb 73 (by decide)
  have h₃ := five_in_73 r hr hb 146 (by decide)
  have h₄ := one_in_17 r hb 219 (by decide)
  have h₅ := one_in_17 r hb 236 (by decide)
  have h₆ := one_in_17 r hb 253 (by decide)
  have a := append_card r 0 73 73
  have b := append_card r 0 146 73
  have c := append_card r 0 219 17
  have d := append_card r 0 236 17
  have e := append_card r 0 253 17
  norm_num at a b c d e
  omega

#print axioms five_in_73
#print axioms eighteen_before_270
end Green17FourBlocks
