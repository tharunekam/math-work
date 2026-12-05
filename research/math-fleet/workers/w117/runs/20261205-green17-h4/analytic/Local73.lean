import Mathlib.Tactic
import ListToCards
import Dyadic

/-! Translate the 73-cell certificate to the original arithmetic progressions. -/

namespace Green17FourBlocks
open Green17Dyadic

def localRed (r : Fin 278 → Bool) (s n : Nat) :=
  (redPoints r).filter (fun i => s ≤ i.val ∧ i.val < s+n)

theorem hits (r : Fin 278 → Bool) (hb : BlueFree r) (a d : Nat)
    (pos : 0 < d) (lim : a + 16*d < 278) :
    ∃ j : Fin 17, r (Fin.ofNat 278 (a+j.val*d)) = true := by
  by_contra! hn
  apply hb ⟨a, by omega⟩ ⟨d, by omega⟩ pos lim
  intro j
  simpa using hn j

theorem noTriple (r : Fin 278 → Bool) (hr : RedFree r) (s x y z : Nat)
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

theorem misses_ne (a d x : Nat) (h : misses a d x = true)
    (j : Fin 17) : a+j.val*d ≠ x := by
  intro eqn
  subst x
  have hj : j.val ≤ 16 := by omega
  have hle := Nat.mul_le_mul_right d hj
  have hmod : (a+j.val*d)%d = a%d := by simp
  simp only [misses, decide_eq_true_eq] at h
  omega

theorem five_in_73 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (lim : s+73 ≤ 278) : 5 ≤ (localRed r s 73).card :=
  Green17Cardinality.five_in_73 r hr hb s lim

theorem append_card (r : Fin 278 → Bool) (s m n : Nat) :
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

theorem one_in_17 (r : Fin 278 → Bool) (hb : BlueFree r) (s : Nat)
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
