prelude
import RamseyOneSidedEnergy

namespace Erdos77OneSided
open Erdos77TripleEnergy (total total_add total_scale total_constant total_congr total_single)
open Erdos77InducedBias (sum_mono)
open Erdos77Welch (dot)

def poly (C D X : Int) : Int := (X-D)*((X+C)*(X+C))

private theorem trace_add (m : Nat) (f g : Nat → Nat → Int) :
    trace m (fun i j => f i j+g i j)=trace m f+trace m g := by
  unfold trace
  simp only [total_add]

private theorem trace_scale (m : Nat) (c : Int) (f : Nat → Nat → Int) :
    trace m (fun i j => c*f i j)=c*trace m f := by
  unfold trace
  simp only [total_scale]

private theorem trace_const (m : Nat) (c : Int) :
    trace m (fun _ _ => c)=(m:Int)*((m:Int)*c) := by
  unfold trace
  simp only [total_constant]

private theorem expansion (C D X : Int) :
    poly C D X + D*C*C = X*X*X+(C+C-D)*(X*X)+(C*C-(D*C+D*C))*X := by
  simp only [poly,Int.mul_sub,Int.mul_add,Int.mul_comm,Int.mul_left_comm]
  omega

/-- A one-sided code bound from the integer cubic (X−D)(X+C)². No lower
bound on distinct row correlations occurs in the hypotheses. -/
theorem one_sided_bound {m n : Nat} (a : Nat → Nat → Int) (C D : Int)
    (d0 : 0≤D) (sep : D+D≤C) (sg : ∀i, i<m → ∀x, x<n → a i x=1 ∨ a i x= -1)
    (cap : ∀i, i<m → ∀j, j<m → i≠j → dot n (a i) (a j)≤D) :
    (C+C-D)*((n:Int)*((m:Int)*(m:Int)))≤(m:Int)*poly C D (n:Int)+(m:Int)*((m:Int)*(D*C*C)) := by
  let X (i j : Nat) := dot n (a i) (a j)
  let U:=C+C-D
  let V:=C*C-(D*C+D*C)
  let R:=D*C*C
  have c0 : 0≤C := by omega
  have u0 : 0≤U := by dsimp only [U]; omega
  have v0 : 0≤V := by
    have h:=Int.mul_le_mul_of_nonneg_right sep c0
    rw [Int.add_mul] at h
    dsimp only [V]
    omega
  have row (i : Nat) (hi : i<m) : total m (fun j => poly C D (X i j))≤poly C D (n:Int) := by
    have pt (j : Nat) (hj : j<m) : poly C D (X i j)≤if i=j then poly C D (n:Int) else 0 := by
      by_cases h : i=j
      · subst j
        have d : X i i=(n:Int) := self_dot (sg i hi)
        rw [d,if_pos rfl]
        exact Int.le_refl _
      · rw [if_neg h]
        have le : X i j≤D := cap i hi j hj h
        exact Int.mul_nonpos_of_nonpos_of_nonneg (Int.sub_nonpos_of_le le) (sq_nonneg _)
    have h:=sum_mono pt
    rwa [total_single,if_pos hi] at h
  have upper:=sum_mono row
  rw [total_constant] at upper
  change trace m (fun i j => poly C D (X i j))≤(m:Int)*poly C D (n:Int) at upper
  have identity := congrArg (trace m) (funext (fun i => funext (fun j => expansion C D (X i j))))
  change trace m (fun i j => poly C D (X i j)+R) =
    trace m (fun i j => X i j*X i j*X i j+U*(X i j*X i j)+V*X i j) at identity
  rw [trace_add,trace_const,trace_add,trace_add,trace_scale,trace_scale] at identity
  have h1:=Int.mul_nonneg v0 (first_moment m n a)
  have h2:=Int.mul_le_mul_of_nonneg_left (second_moment m n a sg) u0
  have h3:=third_moment m n a
  change 0≤V*trace m X at h1
  change U*((n:Int)*((m:Int)*(m:Int)))≤U*trace m (fun i j => X i j*X i j) at h2
  change 0≤trace m (fun i j => X i j*X i j*X i j) at h3
  change U*((n:Int)*((m:Int)*(m:Int)))≤(m:Int)*poly C D (n:Int)+(m:Int)*((m:Int)*R)
  omega

/-- If the cubic bound fails, there is a positively correlated pair. -/
theorem positive_correlation {m n : Nat} (a : Nat → Nat → Int) (C D : Int)
    (d0 : 0≤D) (sep : D+D≤C) (sg : ∀i, i<m → ∀x, x<n → a i x=1 ∨ a i x= -1)
    (gap : (m:Int)*poly C D (n:Int)+(m:Int)*((m:Int)*(D*C*C))<
      (C+C-D)*((n:Int)*((m:Int)*(m:Int)))) : ∃i, i<m ∧ ∃j, j<m ∧ i≠j ∧ D<dot n (a i) (a j) := by
  apply Classical.byContradiction
  intro no
  have cap (i : Nat) (hi : i<m) (j : Nat) (hj : j<m) (ne : i≠j) : dot n (a i) (a j)≤D := by
    by_cases h : D<dot n (a i) (a j)
    · exact (no ⟨i,hi,j,hj,ne,h⟩).elim
    · omega
  have h:=one_sided_bound a C D d0 sep sg cap
  omega

end Erdos77OneSided

#print axioms Erdos77OneSided.one_sided_bound
#print axioms Erdos77OneSided.positive_correlation
