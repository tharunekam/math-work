module

prelude
public import TwoDilationRecurrence
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Erdos41.TwoDilationFrequency
open CubicDilationObstruction CubicSlowVariation TwoDilationRecurrence

def Active (A : Set ℕ) (t n : ℕ) :=
  1/(t:ℝ)≤|density A (2*n)-density A n| ∨ 1/(t:ℝ)≤|density A (3*n)-density A n|

noncomputable def denseBases (A : Set ℕ) (P a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc a b).filter fun v => 0<v ∧ v≤P*count A v

noncomputable def activeBases (A : Set ℕ) (t a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc a b).filter (Active A t)

private theorem multiple_count (X Y : Finset ℕ) (K : ℕ)
    (hit : ∀v∈X,∃m : ℕ,0<m ∧ m≤K ∧ m*v∈Y) : X.card≤K*Y.card := by
  classical
  let m (v : ℕ) := if h : v∈X then (hit v h).choose else 0
  have cert (v : ℕ) (h : v∈X) : 0<m v ∧ m v≤K ∧ m v*v∈Y := by
    simpa only [m,dif_pos h] using (hit v h).choose_spec
  let f (v : ℕ) := (m v,m v*v)
  have bound : X.card≤((Finset.Icc 1 K) ×ˢ Y).card := by
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      obtain ⟨p,hi,w⟩ := cert v hv
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨p,hi⟩,w⟩
    · intro v hv w hw eq
      have same : m v=m w := congrArg Prod.fst eq
      have prod : m v*v=m w*w := congrArg Prod.snd eq
      rw [←same] at prod
      have pos := (cert v hv).1
      by_contra! ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · have h := Nat.mul_lt_mul_of_pos_left lt pos
        omega
      · have h := Nat.mul_lt_mul_of_pos_left gt pos
        omega
  simpa only [Finset.card_product,Nat.card_Icc,Nat.add_sub_cancel] using bound

/-- A cardinality transfer on arbitrary bounded integer intervals. All
constants are uniform over all B3 sets. -/
theorem interval_transfer (P : ℕ) (pp : 0<P) :
    ∃K t : ℕ,0<K ∧ 0<t ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀a b : ℕ,
      (denseBases A P a b).card≤K*(activeBases A t a (K*b)).card := by
  classical
  obtain ⟨K,t,tp,all⟩ := uniform_recurrence P pp
  refine ⟨K+1,t,by omega,tp,?_⟩
  intro A B3 a b
  apply multiple_count
  intro v hv
  obtain ⟨range,pos,dense⟩ := Finset.mem_filter.mp hv
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
  obtain ⟨m,mp,mk,step⟩ := all A B3 v pos dense
  refine ⟨m,mp,by omega,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,step⟩⟩
  · have vm := Nat.mul_le_mul_right v (show 1≤m by omega)
    simp only [Nat.one_mul] at vm
    omega
  · exact Nat.mul_le_mul (show m≤K+1 by omega) hi

/-- When every base v in [a,b] is dense, the expanded interval contains
at least (b+1-a)/K sites where one of the two concrete drifts is large. -/
theorem interval_frequency (P : ℕ) (pp : 0<P) :
    ∃K t : ℕ,0<K ∧ 0<t ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀a b : ℕ,0<a →
      (∀v : ℕ,a≤v → v≤b → v≤P*count A v) →
      b+1-a≤K*(activeBases A t a (K*b)).card := by
  classical
  obtain ⟨K,t,kp,tp,all⟩ := interval_transfer P pp
  refine ⟨K,t,kp,tp,?_⟩
  intro A B3 a b ap dense
  have eq : denseBases A P a b=Finset.Icc a b := by
    ext v
    constructor
    · exact fun hv => (Finset.mem_filter.mp hv).1
    · intro hv
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hv
      exact Finset.mem_filter.mpr ⟨hv,by omega,dense v lo hi⟩
  have bound := all A B3 a b
  rwa [eq,Nat.card_Icc] at bound

end Erdos41.TwoDilationFrequency
#print axioms Erdos41.TwoDilationFrequency.interval_transfer
#print axioms Erdos41.TwoDilationFrequency.interval_frequency
