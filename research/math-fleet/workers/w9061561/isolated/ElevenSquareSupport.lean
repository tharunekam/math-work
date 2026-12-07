prelude
import Init.Data.Fin.Basic
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.TacticsExtra

namespace W9061561.ElevenSquareSupport

/-- The first t summands of the coefficient of x^n in the square of g. -/
def partialSquare (g : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => partialSquare g n t + g t * g (n-t)

def squareCoeff (g : Nat → Nat) (n : Nat) := partialSquare g n (n+1) % 11

private theorem nonzero_product :
    ∀ a b : Fin 11, 0<a.val → 0<b.val → (a.val*b.val+b.val*a.val)%11 ≠ 0 := by
  decide +kernel

private theorem initial_sum (g : Nat → Nat) (i : Nat)
    (hz : ∀ j, 0<j → j<i → g j=0) (t : Nat) (ht : 0<t) (hb : t≤i) :
    partialSquare g i t=g 0*g i := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simp only [partialSquare, Nat.sub_zero, Nat.zero_add]
    | succ u =>
      rw [partialSquare, ih (by omega) (by omega), hz (u+1) (by omega) (by omega)]
      simp only [Nat.zero_mul, Nat.add_zero]

private theorem first (g : Nat → Nat) (d : Nat)
    (hex : ∃ j, 0<j ∧ j≤d ∧ g j≠0) :
    ∃ i, 0<i ∧ i≤d ∧ g i≠0 ∧ ∀ j, 0<j → j<i → g j=0 := by
  induction d with
  | zero => obtain ⟨j,hj,h,_⟩ := hex; omega
  | succ d ih =>
    by_cases hs : ∃ j, 0<j ∧ j≤d ∧ g j≠0
    · obtain ⟨i,hi,hid,hn,hm⟩ := ih hs
      exact ⟨i,hi,by omega,hn,hm⟩
    · obtain ⟨j,hj,hjle,hjv⟩ := hex
      have hjgt : d<j := by
        by_cases hh : d<j
        · exact hh
        · exact (hs ⟨j,hj,by omega,hjv⟩).elim
      refine ⟨j,hj,hjle,hjv,?_⟩
      intro x hx hxl
      by_cases h : g x=0
      · exact h
      · exact (hs ⟨x,hx,by omega,h⟩).elim

/-- A nonconstant polynomial over F₁₁ whose constant and degree-d coefficients
are nonzero has a nonzero square coefficient of positive index at most d. -/
theorem square_has_interior (g : Nat → Nat) (d : Nat) (hd : 0<d)
    (hval : ∀ i, g i<11) (hc : g 0≠0) (hlead : g d≠0) :
    ∃ i, 0<i ∧ i≤d ∧ squareCoeff g i≠0 := by
  obtain ⟨i,hi,hid,hg,hz⟩ := first g d ⟨d,hd,Nat.le_refl _,hlead⟩
  refine ⟨i,hi,hid,?_⟩
  have hx := nonzero_product ⟨g 0,hval 0⟩ ⟨g i,hval i⟩ (by change 0<g 0; omega)
    (by change 0<g i; omega)
  unfold squareCoeff
  rw [partialSquare, initial_sum g i hz i hi (Nat.le_refl _), Nat.sub_self]
  exact hx

theorem no_binomial_square (g : Nat → Nat) (d : Nat) (hd : 0<d)
    (hval : ∀ i, g i<11) (hc : g 0≠0) (hlead : g d≠0) :
    ¬ (∀ i, 0<i → i<2*d → squareCoeff g i=0) := by
  obtain ⟨i,hi,hid,hc'⟩ := square_has_interior g d hd hval hc hlead
  intro h
  exact hc' (h i hi (by omega))

end W9061561.ElevenSquareSupport
