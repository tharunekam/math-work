import ScaledResidueGrowth

/-! Exact pointwise bounded witnesses from the seventy-two shifts
m + 1 dividing 278460 with 5 dividing m + 1. All factors may be composite. -/
namespace Sierpinski.RegisteredShiftFamily
open OffsetDivisors ScaledGrowth

def BoundedWitness (p : ℕ) : Prop :=
  ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
    ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b)

def offsets : List ℕ :=
  [4,9,14,19,29,34,44,59,64,69,84,89,104,129,139,169,179,194,209,254,259,314,339,389,419,454,509,584,594,629,764,779,909,1019,1104,1169,1189,1259,1364,1529,1784,1819,2209,2339,2379,2729,3059,3314,3569,4094,4419,5354,5459,6629,7139,7734,8189,9944,10709,13259,15469,16379,19889,21419,23204,30939,39779,46409,69614,92819,139229,278459]

private theorem table : ∀ m∈offsets, 0<m ∧ 5*((m+1)/5)=m+1 ∧
    278460=(278460/(m+1))*(m+1) := by decide +kernel

private theorem identity {A c B m : ℕ} (period : A=c*(m+1)) (scale : 5*B=m+1) (k : ℕ) :
    5*(B*(c*k+1))=(A*k+1)+m := by
  calc
    5*(B*(c*k+1)) = (m+1)*(c*k+1) := by rw [←Nat.mul_assoc,scale]
    _ = (c*(m+1)*k+1)+m := by ring
    _ = (A*k+1)+m := by rw [←period]

private theorem from_opposites {A c m B k : ℕ} (period : A=c*(m+1)) (scale : 5*B=m+1)
    (positive : 0<m) (large : m≤2*(A*k+1)) (hit : Opposite m (B*(c*k+1))) :
    BoundedWitness (A*k+1) := by
  have eq := identity period scale k
  have off : 5*(B*(c*k+1))-(A*k+1)=m := by omega
  obtain ⟨a,b,ha,hb,hm⟩ := hit
  exact ⟨B*(c*k+1),by omega,by omega,a,b,ha,hb,Or.inl (off.symm ▸ hm)⟩

/-- One factor in a direct target residue yields the registered conclusion. -/
theorem immediate {m k q a b : ℕ} (hm : m∈offsets) (large : m≤2*(278460*k+1))
    (hfactor : q∣(278460/(m+1))*k+1) (ha : a∣(m+1)/5) (hb : b∣(m+1)/5)
    (hclass : m∣a*q+b) : BoundedWitness (278460*k+1) := by
  obtain ⟨positive,scale,period⟩ := table m hm
  apply from_opposites period scale positive large
  exact ⟨a*q,b,Nat.mul_dvd_mul ha hfactor,hb.trans (dvd_mul_right _ _),hclass⟩

/-- Failure at all denominators simultaneously caps the number of growing
shifted factors at each of the listed offsets. Repeated factors count. -/
theorem growth_cap {m k : ℕ} [NeZero m] (hm : m∈offsets) (large : m≤2*(278460*k+1))
    (L : List ℕ) (factors : L.prod∣(278460/(m+1))*k+1)
    (growth : ∀ q∈L, PowerOpposite m ((m+1)/5) q)
    (failure : ¬BoundedWitness (278460*k+1)) :
    2*((residues m ((m+1)/5)).card+L.length)≤m := by
  obtain ⟨positive,scale,period⟩ := table m hm
  by_contra! too_many
  exact failure (from_opposites period scale positive large
    (scaled_opposite_of_factors L growth factors too_many))

end Sierpinski.RegisteredShiftFamily
