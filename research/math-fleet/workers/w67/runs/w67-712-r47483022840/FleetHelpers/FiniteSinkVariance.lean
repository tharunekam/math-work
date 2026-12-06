import FleetHelpers.SinkOrder
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace FleetHelpers.FiniteSinkVariance
open Finset FleetHelpers.TournamentPattern FleetHelpers.SinkOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

private def coeff : ℕ → ℝ
  | 0 => 100
  | 1 => 96150/100000
  | 2 => 60746/100000
  | 3 => 50615/100000
  | 4 => 45898/100000
  | 5 => 43186/100000
  | 6 => 41429/100000
  | 7 => 40200/100000
  | 8 => 39293/100000
  | 9 => 38596/100000
  | 10 => 38044/100000
  | _ => 37597/100000

private theorem step_bounds (n : ℕ) (hn : n < 11) :
    0 ≤ coeff n ∧ 0 ≤ coeff (n+1) ∧ coeff (n+1) < 1 ∧
      4 ≤ 27*coeff n*(1-coeff (n+1))^2 := by
  interval_cases n <;> norm_num [coeff]

private theorem rectangle (a c e w o : ℝ) (ha : 0 ≤ a) (hc : c < 1)
    (h : 4 ≤ 27*a*(1-c)^2) (hw : 0 ≤ w) (ho : o ≤ 1/3-e) :
    c*(max e 0)^3 ≤ w*(o-1/3)^2+a*(max (e-w) 0)^3 := by
  by_cases he : 0 ≤ e
  · rw [max_eq_left he]
    have hs : e^2 ≤ (o-1/3)^2 := by
      nlinarith only [mul_nonneg (by linarith only [ho] : 0 ≤ 1/3-o-e)
        (by linarith only [ho,he] : 0 ≤ 1/3-o+e)]
    have hm := mul_le_mul_of_nonneg_left hs hw
    by_cases ht : 0 ≤ e-w
    · rw [max_eq_left ht]
      have factor : 0 < 27*(1-c)^2 := by
        have : 0 < 1-c := by linarith only [hc]
        positivity
      have s1 := mul_nonneg (sub_nonneg.mpr h) (pow_nonneg ht 3)
      have s2 := mul_nonneg (sq_nonneg (2*(e-w)-3*(1-c)*e))
        (show 0 ≤ (e-w)+3*(1-c)*e by
          have := mul_nonneg (sub_nonneg.mpr hc.le) he
          linarith only [this,ht])
      have eq : 27*(1-c)^2*(w*e^2+a*(e-w)^3-c*e^3) =
          (27*a*(1-c)^2-4)*(e-w)^3+
            (2*(e-w)-3*(1-c)*e)^2*((e-w)+3*(1-c)*e) := by ring
      have nn : 0 ≤ w*e^2+a*(e-w)^3-c*e^3 := by
        by_contra! neg
        linarith only [mul_neg_of_pos_of_neg factor neg, eq, s1, s2]
      linarith only [nn,hm]
    · rw [max_eq_right (le_of_not_ge ht)]
      have k1 := mul_nonneg (sq_nonneg e) (by linarith only [ht] : 0 ≤ w-e)
      have k2 := mul_nonneg (sub_nonneg.mpr hc.le) (pow_nonneg he 3)
      nlinarith only [k1,k2,hm]
  · rw [max_eq_right (le_of_not_ge he),max_eq_right (by linarith only [he,hw] : e-w ≤ 0)]
    nlinarith only [mul_nonneg hw (sq_nonneg (o-1/3))]

private theorem tail (r : I → I → Prop) (x : I → ℝ) (xn : ∀ i, 0 ≤ x i)
    (total : ∑ i,x i=1) (irr : ∀ i, ¬ r i i) (L : List I) (uniq : L.Nodup)
    (ord : Reverse r L) (short : L.length ≤ 11) :
    coeff L.length*(max (1/3-(1-weight x L.toFinset)) 0)^3 ≤
      ∑ i ∈ L.toFinset,x i*(outMass r x i-1/3)^2 := by
  classical
  induction L with
  | nil => norm_num [weight,coeff]
  | cons i l ih =>
    obtain ⟨fresh,hn⟩ := List.nodup_cons.mp uniq
    have off : i ∉ l.toFinset := by simpa using fresh
    have len : l.length < 11 := by
      simp only [List.length_cons] at short
      omega
    have htail := ih hn ord.2 len.le
    have noOut : ∀ j ∈ (i::l).toFinset,¬r i j := by
      intro j hj
      rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with h | h
      · subst j
        exact irr i
      · exact ord.1 j h
    have join : weight x (i::l).toFinset=x i+weight x l.toFinset := by simp [weight,off]
    have limit := out_le_complement r x xn total i _ noOut
    rw [join] at limit
    obtain ⟨a,_c,hc,h⟩ := step_bounds l.length len
    have rec := rectangle _ _ (1/3-(1-(x i+weight x l.toFinset))) (x i)
      (outMass r x i) a hc h (xn i) (by linarith only [limit])
    rw [show 1/3-(1-(x i+weight x l.toFinset))-x i=1/3-(1-weight x l.toFinset) by ring] at rec
    rw [join,List.toFinset_cons,sum_insert off,List.length_cons]
    linarith only [rec,htail]

/-- An acyclic list of at most eleven colours and mass 2/3+q supplies
a finite variance constant of at least three eighths. -/
theorem variance_eleven (r : I → I → Prop) (x : I → ℝ) (xn : ∀ i, 0 ≤ x i)
    (total : ∑ i,x i=1) (irr : ∀ i, ¬r i i) (L : List I) (uniq : L.Nodup)
    (ord : Reverse r L) (short : L.length ≤ 11) (q : ℝ) (hq : 0 ≤ q)
    (included : weight x L.toFinset = 2/3+q) :
    (3/8)*q^3 ≤ ∑ i,x i*(outMass r x i-1/3)^2 := by
  have h := tail r x xn total irr L uniq ord short
  rw [included,show 1/3-(1-(2/3+q))=q by ring,max_eq_left hq] at h
  have hc : (3/8:ℝ) ≤ coeff L.length := by
    generalize L.length = n at short ⊢
    interval_cases n <;> norm_num [coeff]
  have trunc := sum_le_sum_of_subset_of_nonneg (f:=fun i=>x i*(outMass r x i-1/3)^2)
    (subset_univ L.toFinset) (fun i _ _=>mul_nonneg (xn i) (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hq 3),h,trunc]

theorem variance (r : I → I → Prop) (x : I → ℝ) (xn : ∀ i, 0 ≤ x i)
    (total : ∑ i,x i=1) (irr : ∀ i, ¬r i i) (L : List I) (uniq : L.Nodup)
    (ord : Reverse r L) (short : L.length ≤ 10) (q : ℝ) (hq : 0 ≤ q)
    (included : weight x L.toFinset = 2/3+q) :
    (3/8)*q^3 ≤ ∑ i,x i*(outMass r x i-1/3)^2 :=
  variance_eleven r x xn total irr L uniq ord (by omega) q hq included

end FleetHelpers.FiniteSinkVariance
