import FleetHelpers.WeakBipartiteSampling
import FleetHelpers.OrderedTripleCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FleetHelpers.WeakBipartiteOrdinary
open Finset WeakBipartiteSampling
variable {I J : Type*} [Fintype I] [Fintype J]

def rule (A : I→I→J→Bool) (B : I→J→J→Bool) : I⊕J→I⊕J→I⊕J→Bool
  | .inl i,.inl k,.inr j => A i k j
  | .inl i,.inr j,.inl k => A i k j
  | .inr j,.inl i,.inl k => A i k j
  | .inl i,.inr j,.inr l => B i j l
  | .inr j,.inl i,.inr l => B i j l
  | .inr j,.inr l,.inl i => B i j l
  | _,_,_ => false

def totalA (A : I→I→J→Bool) : ℕ := ∑ i,∑ k,∑ j,(A i k j).toNat
def totalB (B : I→J→J→Bool) : ℕ := ∑ i,∑ j,∑ l,(B i j l).toNat

theorem total_rules (A : I→I→J→Bool) (B : I→J→J→Bool) :
    (∑ i,∑ j,∑ k,(rule A B i j k).toNat)=3*totalA A+3*totalB B := by
  have a1 : (∑ i:I,∑ j:J,∑ k:I,(A i k j).toNat)=totalA A := by
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have a2 : (∑ j:J,∑ i:I,∑ k:I,(A i k j).toNat)=totalA A := by
    rw [sum_comm]
    exact a1
  have b1 : (∑ j:J,∑ i:I,∑ l:J,(B i j l).toNat)=totalB B := by
    change (∑ j:J,∑ i:I,∑ l:J,(B i j l).toNat)=∑ i:I,∑ j:J,∑ l:J,(B i j l).toNat
    rw [sum_comm]
  have b2 : (∑ j:J,∑ l:J,∑ i:I,(B i j l).toNat)=totalB B := by
    rw [← b1]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
  simp only [Fintype.sum_sum_type,rule,Bool.toNat_false,sum_const_zero,zero_add,add_zero,sum_add_distrib]
  rw [a1,a2,b1,b2]
  unfold totalA totalB
  omega

def uniformLaw (h : 0<Fintype.card I) : Law I where
  weight := fun _=>(Fintype.card I:ℝ)⁻¹
  nonnegative := fun _=>inv_nonneg.mpr (Nat.cast_nonneg _)
  normalized := by
    have hi : (Fintype.card I:ℝ)≠0 := by exact_mod_cast h.ne'
    simp [nsmul_eq_mul,hi]

theorem average (hi : 0<Fintype.card I) (f : I→ℝ) :
    av (uniformLaw hi) f=(∑ i,f i)/(Fintype.card I:ℝ) := by
  simp only [av,uniformLaw,← mul_sum,div_eq_mul_inv,mul_comm]

theorem countA (hi : 0<Fintype.card I) (hj : 0<Fintype.card J) (A : I→I→J→Bool) :
    meanA (uniformLaw hi) (uniformLaw hj) A =
      (totalA A:ℝ)/((Fintype.card I:ℝ)^2*(Fintype.card J:ℝ)) := by
  have ai : (Fintype.card I:ℝ)≠0 := by exact_mod_cast hi.ne'
  have bj : (Fintype.card J:ℝ)≠0 := by exact_mod_cast hj.ne'
  simp only [meanA,average,← sum_div,totalA,Nat.cast_sum]
  field_simp [ai,bj] <;> ring
theorem countB (hi : 0<Fintype.card I) (hj : 0<Fintype.card J) (B : I→J→J→Bool) :
    meanB (uniformLaw hi) (uniformLaw hj) B =
      (totalB B:ℝ)/((Fintype.card I:ℝ)*(Fintype.card J:ℝ)^2) := by
  have ai : (Fintype.card I:ℝ)≠0 := by exact_mod_cast hi.ne'
  have bj : (Fintype.card J:ℝ)≠0 := by exact_mod_cast hj.ne'
  simp only [meanB,average,← sum_div,totalB,Nat.cast_sum]
  field_simp [ai,bj] <;> ring

theorem count_bound [DecidableEq I] [DecidableEq J] (H : Finset (Finset (I⊕J)))
    (hu : ∀ e∈H,e.card=3) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (sub : ∀ i j k,({i,j,k}:Finset (I⊕J))∈H → rule A B i j k=true) :
    6*H.card≤3*totalA A+3*totalB B := by
  classical
  have h := OrderedTripleCount.bound H hu (fun i j k=>rule A B i j k=true) sub
  rw [← total_rules]
  refine h.trans_eq ?_
  let P := fun t : (I⊕J)×(I⊕J)×(I⊕J)=>rule A B t.1 t.2.1 t.2.2=true
  change (univ.filter P).card=_
  calc
    _ = ∑ t∈univ.filter P,(1:ℕ) := by simp
    _ = ∑ t : (I⊕J)×(I⊕J)×(I⊕J),(rule A B t.1 t.2.1 t.2.2).toNat := by
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      dsimp only [P]
      cases rule A B t.1 t.2.1 t.2.2 <;> rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- Exact ordered-triple normalization for a finite family supported on the two
crossing types. A term for repeated vertices is allowed by the abstract rule
only if the four-point obstruction remains valid. -/
theorem normalized [DecidableEq I] [DecidableEq J] (H : Finset (Finset (I⊕J)))
    (hu : ∀ e∈H,e.card=3) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (sub : ∀ i j k,({i,j,k}:Finset (I⊕J))∈H → rule A B i j k=true)
    (tetra : squareFree A B) (hj : 0<Fintype.card J) (sized : Fintype.card J≤Fintype.card I) :
    729*(6*H.card)≤400*(Fintype.card I+Fintype.card J)^3 := by
  have hi : 0<Fintype.card I := hj.trans_le sized
  let a : ℝ := Fintype.card I
  let b : ℝ := Fintype.card J
  have ap : 0<a := by dsimp [a]; exact_mod_cast hi
  have bp : 0<b := by dsimp [b]; exact_mod_cast hj
  have np : 0<a+b := add_pos ap bp
  have ba : b≤a := by dsimp [a,b]; exact_mod_cast sized
  have unit : a/(a+b)+b/(a+b)=1 := by rw [← add_div,div_self np.ne']
  have h := upper (uniformLaw hi) (uniformLaw hj) A B tetra (a/(a+b)) (b/(a+b))
    (div_nonneg ap.le np.le) (div_nonneg bp.le np.le) (div_le_div_of_nonneg_right ba np.le) unit
  rw [countA,countB] at h
  change 3*(a/(a+b))*(b/(a+b)) *
    ((a/(a+b))*((totalA A:ℝ)/(a^2*b))+(b/(a+b))*((totalB B:ℝ)/(a*b^2)))≤400/729 at h
  have eq : 3*(a/(a+b))*(b/(a+b)) *
      ((a/(a+b))*((totalA A:ℝ)/(a^2*b))+(b/(a+b))*((totalB B:ℝ)/(a*b^2))) =
      (3*(totalA A:ℝ)+3*(totalB B:ℝ))/(a+b)^3 := by
    field_simp [ap.ne',bp.ne',np.ne']
    <;> ring
  rw [eq] at h
  have num := (div_le_iff₀ (pow_pos np 3)).mp h
  have counts : ((6*H.card:ℕ):ℝ)≤3*(totalA A:ℝ)+3*(totalB B:ℝ) := by exact_mod_cast count_bound H hu A B sub
  have final : (729:ℝ)*((6*H.card:ℕ):ℝ)≤400*(a+b)^3 := by linarith only [num,counts]
  dsimp only [a,b] at final
  exact_mod_cast final

end FleetHelpers.WeakBipartiteOrdinary
