import W96PeakBudget

/-! # The terminal Sidon deficit at an earlier grid checkpoint

The classical Erdős–Turán upper bound applied to the tail gives a sharp
leading cost for an empty or small early checkpoint. The finite version
here uses only natural arithmetic and connoranderson's canonical shifted
interval population bound (PR 18715), through `W96PeakBudget`.
-/

namespace W96PeakTerminalGrid

open Finset W96PeakBudget

private theorem double_choose (h : ℕ) : 2*h.choose 2≤h^2 := by
  cases h with
  | zero => decide
  | succ k =>
    have he := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right,Nat.add_one_sub_one] at he
    nlinarith [Nat.zero_le k]

/-- A Sidon subset of any interval of at most p⁴ integers has at most
p²+p marks. The ambient Sidon set can extend beyond the interval. -/
theorem interval_fourth_bound (S E : Finset ℕ) (sid : IsSidon (S:Set ℕ)) (sub : E⊆S)
    {u D p : ℕ} (hp : 0<p) (span : D≤p^4) (inside : ∀ x∈E, u≤x ∧ x<u+D) :
    E.card≤p^2+p := by
  let h := p^3
  have hh : 0<h := by dsimp [h]; positivity
  have cap := progression_population_budget ({()} : Finset Unit) (S:Set ℕ) sid (fun _ => E)
    (fun _ => 0) (fun _ => u) (fun _ => D) (fun _ => 1) 1 h (p^4+h)
    (by decide) hh (fun _ _ x hx => inside x hx)
    (fun _ _ x hx => by simpa using sub hx)
    (fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _)
    (by intro i hi; simp only [one_mul]; omega)
  simp only [sum_singleton,one_mul] at cap
  have full := cap.trans (Nat.mul_le_mul_left (p^4+h) (Nat.add_le_add_left (double_choose h) _))
  have scaled : p^6*E.card^2≤p^6*((p+1)*(E.card+p^3)) := by
    dsimp only [h] at full
    nlinarith only [full]
  have simple := Nat.le_of_mul_le_mul_left scaled (show 0<p^6 by positivity)
  by_contra! large
  obtain ⟨w,eq⟩ := Nat.exists_eq_add_of_le (show p^2+p+1≤E.card by omega)
  rw [eq] at simple
  nlinarith only [simple,show 0<p^2 by positivity,Nat.zero_le (p^2*w),Nat.zero_le (p*w),
    Nat.zero_le (w^2),Nat.zero_le w]

/-- An exact square bound using the lower as well as the upper fourth
power. There are no real roots or asymptotic constants in the error. -/
theorem interval_square (S E : Finset ℕ) (sid : IsSidon (S:Set ℕ)) (sub : E⊆S)
    {u D k : ℕ} (lower : k^4≤D) (upper : D≤(k+1)^4) (inside : ∀ x∈E, u≤x ∧ x<u+D) :
    E.card^2≤D+6*(k+1)^3 := by
  have bound := interval_fourth_bound S E sid sub (Nat.succ_pos k) upper inside
  nlinarith only [Nat.pow_le_pow_left bound 2,lower,Nat.zero_le k,Nat.zero_le (k^2)]

/-- A small grid prefix forces a terminal deficit. The case of zero marks
at x already costs x units, up to an explicit fourth-root error. -/
theorem checkpoint_deficit (S : Finset ℕ) (sid : IsSidon (S:Set ℕ)) {Y x k : ℕ}
    (inside : ∀ a∈S, a≤Y) (hx : x≤Y) (lower : k^4≤Y-x) (upper : Y-x≤(k+1)^4) :
    x+S.card^2 ≤ Y+2*S.card*(S.filter (·≤x)).card+6*(k+1)^3 := by
  let early := S.filter (·≤x)
  let tail := S\early
  have sub : early⊆S := filter_subset _ _
  have later : tail.card+early.card=S.card := by
    rw [show tail.card=S.card-early.card from card_sdiff_of_subset sub]
    exact Nat.sub_add_cancel (card_le_card sub)
  have fit (a : ℕ) (ha : a∈tail) : x+1≤a ∧ a<(x+1)+(Y-x) := by
    obtain ⟨mem,late⟩ := mem_sdiff.mp ha
    have ax : x<a := by
      by_contra! before
      exact late (mem_filter.mpr ⟨mem,before⟩)
    have bound := inside a mem
    omega
  have sq := interval_square S tail sid (sdiff_subset) lower upper fit
  have back : Y-x+x=Y := Nat.sub_add_cancel hx
  change x+S.card^2≤Y+2*S.card*early.card+6*(k+1)^3
  rw [←later]
  nlinarith only [sq,back,Nat.zero_le (early.card^2)]

/-- Every nonnegative integer has the fourth-root bracket used above. -/
theorem fourth_root_bracket (D : ℕ) : ∃ k : ℕ, k^4≤D ∧ D<(k+1)^4 := by
  induction D with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ d ih =>
    obtain ⟨k,hlo,hhi⟩ := ih
    by_cases below : d+1<(k+1)^4
    · exact ⟨k,by omega,below⟩
    · refine ⟨k+1,by omega,?_⟩
      have jump : (k+1)^4<(k+1+1)^4 := by
        nlinarith only [Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]
      omega

end W96PeakTerminalGrid
