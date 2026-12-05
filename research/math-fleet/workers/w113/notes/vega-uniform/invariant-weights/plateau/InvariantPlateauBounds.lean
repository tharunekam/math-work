import InvariantPlateauInteger
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace VegaPlateauInteger

noncomputable section

def Aff.value (u : Aff) (t : ℝ) : ℝ := (u.c : ℝ) + (u.s : ℝ)*t
def Poly.value (q : Poly) (t : ℝ) : ℝ := (q.a : ℝ)+(q.b : ℝ)*t+(q.c : ℝ)*t^2

private theorem num_at (u : Aff) (l : Int) (t : ℝ) (eq : 240*t=(l:ℝ)) :
    (num u l : ℝ) = 240*u.value t := by
  unfold num Aff.value
  push_cast
  rw [←eq]
  ring

private theorem control_at (q : Poly) (l : Int) (t : ℝ) (eq : 240*t=(l:ℝ)) :
    (control q l l : ℝ) = 2*240^2*q.value t := by
  unfold control Poly.value
  push_cast
  rw [←eq]
  ring

private theorem point_sound (r : Row) (l : Int) (t : ℝ) (eq : 240*t=(l:ℝ))
    (fit : 0≤r.residual.value t) (room : 0≤r.slack.value t)
    (test : pointCheck r l=true) : 0≤r.gap.value t := by
  have h : num r.residual l < 0 ∨ num r.slack l < 0 ∨ 0≤control r.gap l l := of_decide_eq_true test
  rcases h with neg | neg | good
  · have hn : (num r.residual l : ℝ)<0 := by exact_mod_cast neg
    rw [num_at _ _ _ eq] at hn
    linarith
  · have hn : (num r.slack l : ℝ)<0 := by exact_mod_cast neg
    rw [num_at _ _ _ eq] at hn
    linarith
  · have hp : 0≤(control r.gap l l : ℝ) := by exact_mod_cast good
    rw [control_at _ _ _ eq] at hp
    linarith

private theorem excluded_impossible (u : Aff) (l h : Int) (t : ℝ)
    (lo : (l:ℝ)<240*t) (hi : 240*t<(h:ℝ)) (nonnegative : 0≤u.value t)
    (test : excluded u l h=true) : False := by
  have cert : num u l≤0 ∧ num u h≤0 ∧ (num u l<0 ∨ num u h<0) := of_decide_eq_true test
  have left : (num u l : ℝ)≤0 := by exact_mod_cast cert.1
  have right : (num u h : ℝ)≤0 := by exact_mod_cast cert.2.1
  have posL : 0<(h:ℝ)-240*t := sub_pos.mpr hi
  have posR : 0<240*t-(l:ℝ) := sub_pos.mpr lo
  have span : 0≤(h:ℝ)-(l:ℝ) := sub_nonneg.mpr (lo.trans hi).le
  have identity : ((h:ℝ)-(l:ℝ))*(240*u.value t) =
      ((h:ℝ)-240*t)*(num u l : ℝ) + (240*t-(l:ℝ))*(num u h : ℝ) := by
    unfold num Aff.value
    push_cast
    ring
  have lhs : 0≤((h:ℝ)-(l:ℝ))*(240*u.value t) :=
    mul_nonneg span (mul_nonneg (by norm_num) nonnegative)
  rcases cert.2.2 with neg | neg
  · have negR : (num u l : ℝ)<0 := by exact_mod_cast neg
    linarith only [identity,lhs,mul_neg_of_pos_of_neg posL negR,
      mul_nonpos_of_nonneg_of_nonpos posR.le right]
  · have negR : (num u h : ℝ)<0 := by exact_mod_cast neg
    linarith only [identity,lhs,mul_neg_of_pos_of_neg posR negR,
      mul_nonpos_of_nonneg_of_nonpos posL.le left]

private theorem bernstein_nonnegative (q : Poly) (l h : Int) (t : ℝ)
    (lo : (l:ℝ)<240*t) (hi : 240*t<(h:ℝ))
    (c0 : 0≤control q l l) (c1 : 0≤control q l h) (c2 : 0≤control q h h) : 0≤q.value t := by
  have b0 : 0≤(control q l l : ℝ) := by exact_mod_cast c0
  have b1 : 0≤(control q l h : ℝ) := by exact_mod_cast c1
  have b2 : 0≤(control q h h : ℝ) := by exact_mod_cast c2
  have p : 0<(h:ℝ)-240*t := sub_pos.mpr hi
  have v : 0<240*t-(l:ℝ) := sub_pos.mpr lo
  have span : 0<(h:ℝ)-(l:ℝ) := sub_pos.mpr (lo.trans hi)
  have identity : (((h:ℝ)-(l:ℝ))^2*(2*240^2))*q.value t =
      ((h:ℝ)-240*t)^2*(control q l l : ℝ) +
      2*((h:ℝ)-240*t)*(240*t-(l:ℝ))*(control q l h : ℝ) +
      (240*t-(l:ℝ))^2*(control q h h : ℝ) := by
    unfold control Poly.value
    push_cast
    ring
  have rhs : 0 ≤ (((h:ℝ)-(l:ℝ))^2*(2*240^2))*q.value t := by
    rw [identity]
    positivity
  by_contra! neg
  have bad := mul_neg_of_pos_of_neg (show 0<((h:ℝ)-(l:ℝ))^2*(2*240^2) by positivity) neg
  exact (not_lt_of_ge rhs) bad

private theorem or_cases {a b : Bool} (h : (a || b)=true) : a=true ∨ b=true := by
  cases a <;> cases b <;> simp_all

private theorem cell_sound (r : Row) (l h : Int) (t : ℝ)
    (lo : (l:ℝ)<240*t) (hi : 240*t<(h:ℝ))
    (fit : 0≤r.residual.value t) (room : 0≤r.slack.value t)
    (test : cellCheck r l h=true) : 0≤r.gap.value t := by
  have choices : excluded r.residual l h=true ∨ excluded r.slack l h=true ∨
      (0≤control r.gap l l ∧ 0≤control r.gap l h ∧ 0≤control r.gap h h) := by
    simpa [cellCheck,or_assoc] using test
  rcases choices with missing | missing | ⟨a,b,c⟩
  · exact (excluded_impossible _ l h t lo hi fit missing).elim
  · exact (excluded_impossible _ l h t lo hi room missing).elim
  · exact bernstein_nonnegative _ l h t lo hi a b c

/-- The rational certificate gives a lower bound for all real parameters up to 1/10.
In the exceptional case the lower bound is the exact crossing quadratic. -/
theorem verified_lower (r : Row) (test : verified r=true) (t : ℝ)
    (lo : 0≤t) (hi : t≤1/10) (fit : 0≤r.residual.value t) (room : 0≤r.slack.value t) :
    min 0 (4-40*t-16*t^2) ≤ r.gap.value t := by
  rcases or_cases test with special | ordinary
  · have h : r.gap.a=4 ∧ r.gap.b=(-40) ∧ r.gap.c=(-16) := of_decide_eq_true special
    have exactValue : r.gap.value t = 4-40*t-16*t^2 := by
      unfold Poly.value
      rw [h.1,h.2.1,h.2.2]
      push_cast
      ring
    rw [exactValue]
    exact min_le_right _ _
  have all : pointCheck r 0=true ∧ pointCheck r 15=true ∧ pointCheck r 20=true ∧
      pointCheck r 24=true ∧ cellCheck r 0 15=true ∧ cellCheck r 15 20=true ∧
      cellCheck r 20 24=true := by simpa [and_assoc] using ordinary
  obtain ⟨pt0,pt15,pt20,pt24,c15,c20,c24⟩ := all
  apply (min_le_left _ _).trans
  by_cases zero : 240*t=0
  · exact point_sound r 0 t (by simpa using zero) fit room pt0
  have positive : 0<240*t := lt_of_le_of_ne (by linarith) (Ne.symm zero)
  rcases lt_trichotomy (240*t) 15 with a | a | a
  · exact cell_sound r 0 15 t (by simpa using positive) (by simpa using a) fit room c15
  · exact point_sound r 15 t (by simpa using a) fit room pt15
  rcases lt_trichotomy (240*t) 20 with b | b | b
  · exact cell_sound r 15 20 t (by simpa using a) (by simpa using b) fit room c20
  · exact point_sound r 20 t (by simpa using b) fit room pt20
  by_cases last : 240*t=24
  · exact point_sound r 24 t (by simpa using last) fit room pt24
  · have below : 240*t<24 := lt_of_le_of_ne (by linarith) last
    exact cell_sound r 20 24 t (by simpa using b) (by simpa using below) fit room c24

end
end VegaPlateauInteger
#print axioms VegaPlateauInteger.verified_lower
