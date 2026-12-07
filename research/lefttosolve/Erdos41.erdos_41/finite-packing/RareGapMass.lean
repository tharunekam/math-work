module
prelude
public import FiniteWindowDuality
public import Init.Data.Int.OfNat
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas
public import Init.ByCases
public import Init.Omega
public import Init.Grind

@[expose] public section
namespace Erdos41.RareGapMass
open IntegerHistogram FiniteWindowDuality

private theorem sums (xs : List Nat) :
    total (fun x : Nat => (x:Int)) xs = (xs.sum: Int) ∧
    total (fun x : Nat => (x:Int)^2) xs = (((xs.map (fun x => x^2)).sum : Nat) : Int) ∧
    total (fun _ : Nat => (1:Int)) xs = (xs.length:Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.sum_cons,List.map_cons,List.length_cons,Int.natCast_add,
      Int.natCast_pow,Int.natCast_succ, ih.1,ih.2.1,ih.2.2]
    exact ⟨True.intro,True.intro,by omega⟩

theorem count_cauchy (xs : List Nat) :
    xs.sum^2 ≤ (xs.map (fun x => x^2)).sum*xs.length := by
  have h := cauchy xs (fun x : Nat => (x:Int)) (fun _ => 1)
  simp only [Int.mul_one,Int.one_pow] at h
  rw [(sums xs).1,(sums xs).2.1,(sums xs).2.2] at h
  exact Int.ofNat_le.mp h

theorem tail (xs : List Nat) (n : Nat) :
    xs.sum ≤ (xs.filter (fun x => decide (n<x))).sum+n*xs.length ∧
    ((xs.filter (fun x => decide (n<x))).map (fun x => x^2)).sum ≤
      (xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : n<x
    · simp [h,Nat.mul_succ] <;> omega
    · simp [h,Nat.mul_succ] <;> omega

/-- A finite first/second-moment ledger forces many high-mass centers. -/
theorem heavy (xs : List Nat) (n L X : Nat) (large : 32≤n) (wide : n≤L)
    (span : 32*(X+1)≤n*L) (support : xs.length≤X+L+1)
    (mass : n^2*L ≤ 2*xs.sum+n*L)
    (energy : (xs.map (fun x => x^2)).sum ≤ 5*n*L^2) :
    n^3 ≤ 80*(xs.filter (fun x => decide (2*n<x))).length := by
  let ys := xs.filter (fun x => decide (2*n<x))
  have tail' := tail xs (2*n)
  change xs.sum≤ys.sum+(2*n)*xs.length ∧ _ at tail'
  have len := Nat.mul_le_mul_left n support
  have h1 := Nat.mul_le_mul_left n span
  have h2 := Nat.mul_le_mul_right (n*L) large
  have ea : n*(32*(X+1))=32*(n*(X+1)) := by grind
  have eb : n*(n*L)=n^2*L := by grind
  have ec : n*(X+L+1)=n*(X+1)+n*L := by grind
  have eq : (2*n)*xs.length=2*(n*xs.length) := by grind
  have hsmall : 8*((2*n)*xs.length)≤n^2*L := by omega
  have big : n^2*L≤4*ys.sum := by omega
  have square := Nat.pow_le_pow_left big 2
  have cs := count_cauchy ys
  have energy' : (ys.map (fun x => x^2)).sum≤5*n*L^2 := Nat.le_trans tail'.2 energy
  have mult := Nat.mul_le_mul_right ys.length energy'
  have e1 : (n^2*L)^2=(n*L^2)*n^3 := by grind
  have e2 : (4*ys.sum)^2=16*(ys.sum^2) := by grind
  have e3 : (n*L^2)*(80*ys.length)=16*((5*n*L^2)*ys.length) := by grind
  have pp : 0<n*L^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  exact Nat.le_of_mul_le_mul_left
    (show (n*L^2)*n^3 ≤ (n*L^2)*(80*ys.length) by omega) pp

end Erdos41.RareGapMass
#print axioms Erdos41.RareGapMass.count_cauchy
#print axioms Erdos41.RareGapMass.tail
#print axioms Erdos41.RareGapMass.heavy
