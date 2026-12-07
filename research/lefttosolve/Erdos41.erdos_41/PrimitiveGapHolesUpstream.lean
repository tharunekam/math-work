import PrimitiveGapHoles
import StructuralUpstream
import OMAReductions.R_Erdos41_erdos_41_R2

namespace Erdos41.PrimitiveGapHoles
open Filter Set OMA.R_Erdos41_erdos_41_R2
open ListTripleBridge PrimitiveGapExclusion

private theorem sorted_range (n : ℕ) : (List.range n).Pairwise (·<·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    have eq : b=n := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hb
    exact eq.symm ▸ List.mem_range.mp ha

/-- A cubically capped increasing B3 row forces quadratically many
missing proper pair displacements at the corresponding rank scale. -/
theorem cubic_cap_forces_holes {P : ℕ → Prop} (B : Unique P)
    (f : ℕ → ℕ) (strict : StrictMono f) (sites : ∀i,P (f i))
    (D : ℕ) (cap : ∀i,f i≤D*(i+1)^3) (R : ℕ) (holes : List ℕ)
    (cover : ∀d,0<d → d≤R → ¬Witness P d → d∈holes) :
    R^2 ≤ 512*D^2*(holes.length+1)^3 := by
  classical
  have grows (i : ℕ) : i≤f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have h := strict (Nat.lt_succ_self i); omega
  have above : ∃i,R<f i := ⟨R+1,by have h := grows (R+1); omega⟩
  let n := Nat.find above
  have high : R<f n := Nat.find_spec above
  let row := (List.range n).map f
  have sorted : row.Pairwise (·<·) := by
    exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun _ _ h => strict h) (sorted_range n))
  have localSites (v : ℕ) (hv : v∈row) : P v ∧ 0≤v ∧ v≤0+R := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have less : i<n := List.mem_range.mp hi
    have small := Nat.find_min above less
    exact ⟨sites i,Nat.zero_le _,by omega⟩
  have deficit := count B row holes sorted localSites cover
  simp only [row,List.length_map,List.length_range] at deficit
  have poly : (n+1)^2+4*n ≤ 4*(n*n+1) := by
    cases n with
    | zero => decide
    | succ k => simp only [Nat.succ_eq_add_one]; nlinarith [Nat.zero_le (k*k)]
  have square : (n+1)^2≤8*(holes.length+1) := by nlinarith only [poly,deficit]
  have before := Nat.pow_le_pow_left (Nat.le_of_lt (high.trans_le (cap n))) 2
  have after := Nat.mul_le_mul_left (D^2) (Nat.pow_le_pow_left square 3)
  calc
    R^2 ≤ (D*(n+1)^3)^2 := before
    _ = D^2*((n+1)^2)^3 := by ring
    _ ≤ D^2*(8*(holes.length+1))^3 := after
    _ = 512*D^2*(holes.length+1)^3 := by ring

/-- The exact original counting liminf vanishes whenever the global
proper four-discrepancy holes have liminf H(R)/R^(2/3)=0. The hypothesis
uses only an integer inequality and a finite list covering the holes. -/
theorem counting_liminf_eq_zero_of_sparse_holes (A : Set ℕ)
    (B : NtupleCondition A 3) (infinite : A.Infinite)
    (sparse : ∀K : ℕ, ∃R (holes : List ℕ),
      (∀d,0<d → d≤R → ¬Witness (fun a => a∈A) d → d∈holes) ∧
      K*(holes.length+1)^3<R^2) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) = 0 := by
  classical
  by_contra hz
  obtain ⟨d,_,eventual⟩ := (liminf_ne_zero_iff_cubic_enumeration B infinite).mp hz
  obtain ⟨r,rBound⟩ := eventually_atTop.mp eventual
  let f := Nat.nth (·∈A)
  have strict : StrictMono f := Nat.nth_strictMono infinite
  let D := max (d^3) (f r)
  have cap (i : ℕ) : f i≤D*(i+1)^3 := by
    by_cases late : r≤i
    · have z := rBound i late
      rw [mul_pow] at z
      exact z.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · have z : f i≤D := (strict.monotone (Nat.le_of_not_ge late)).trans (le_max_right _ _)
      exact z.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have sites (i : ℕ) : f i∈A := by
    have whole : range f=A := Nat.range_nth_of_infinite infinite
    exact whole ▸ (show f i∈range f from ⟨i,rfl⟩)
  have unique : Unique (fun a => a∈A) := (list_B3_iff_upstream _).mpr B
  obtain ⟨R,holes,cover,less⟩ := sparse (512*D^2)
  exact (Nat.not_lt_of_ge (cubic_cap_forces_holes unique f strict sites D cap R holes cover)) less

end Erdos41.PrimitiveGapHoles
#print axioms Erdos41.PrimitiveGapHoles.cubic_cap_forces_holes
#print axioms Erdos41.PrimitiveGapHoles.counting_liminf_eq_zero_of_sparse_holes
