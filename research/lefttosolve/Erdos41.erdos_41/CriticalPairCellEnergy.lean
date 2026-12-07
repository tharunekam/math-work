module
prelude
public import IntegerHistogram

@[expose] public section
namespace Erdos41.CriticalPairCellEnergy
open IntegerHistogram

private theorem total_nonneg {I : Type} (f : I → Int) (cells : List I)
    (h : ∀ i ∈ cells, 0 ≤ f i) : 0 ≤ total f cells := by
  induction cells with
  | nil => exact Int.le_refl 0
  | cons i tl ih =>
    exact Int.add_nonneg (h i (.head _)) (ih (fun j hj => h j (.tail _ hj)))

private theorem tangent (n s x : Int) (hn : 0≤n) (hs : 0≤s) (hx : 0≤x) :
    0 ≤ n^3*x^3 - 3*n*s^2*x + 2*s^3 := by
  have hm := Int.mul_nonneg hn hx
  have h2 : 0≤n*x+2*s := by omega
  have h := Int.mul_nonneg (Int.sq_nonneg (n*x-s)) h2
  have eq : (n*x-s)^2*(n*x+2*s)=n^3*x^3 - 3*n*s^2*x + 2*s^3 := by grind
  exact eq ▸ h

private theorem sum_tangent {I : Type} (f : I → Int) (cells : List I) (n s : Int)
    (hn : 0≤n) (hs : 0≤s) (hf : ∀ i ∈ cells, 0≤f i) :
    0 ≤ n^3*total (fun i => (f i)^3) cells - 3*n*s^2*total f cells +
      2*s^3*total (fun _ => 1) cells := by
  induction cells with
  | nil => simp [total]
  | cons i tl ih =>
    have a := tangent n s (f i) hn hs (hf i (.head _))
    have b := ih (fun j hj => hf j (.tail _ hj))
    have add := Int.add_nonneg a b
    simp only [total]
    grind only

/-- Finite cubic mean inequality without division or restrictions on the number of bins. -/
theorem cubic_mean {I : Type} (f : I → Int) (cells : List I) (hf : ∀ i ∈ cells, 0≤f i) :
    (total f cells)^3 ≤ (total (fun _ => 1) cells)^2*total (fun i => (f i)^3) cells := by
  cases cells with
  | nil => simp [total]
  | cons i tl =>
    let c := i::tl
    let n := total (fun _ => 1) c
    let s := total f c
    let v := total (fun j => (f j)^3) c
    have nn : 0<n := by
      have h := total_nonneg (fun _ : I => (1:Int)) tl (fun _ _ => by decide)
      change 0<1+total (fun _ : I => (1:Int)) tl
      omega
    have h := sum_tangent f c n s (by omega) (total_nonneg f c hf) hf
    change 0 ≤ n^3*v-3*n*s^2*s+2*s^3*n at h
    have eq : n^3*v-3*n*s^2*s+2*s^3*n=n*(n^2*v)-n*s^3 := by grind
    rw [eq] at h
    exact Int.le_of_mul_le_mul_left (by omega : n*s^3 ≤ n*(n^2*v)) nn

/-- The heavy-bin threshold converts successive disjoint choices into a cubic lower bound. -/
theorem heavy (m d r : Int) (hm : 0≤m) (large : 8*d≤m)
    (greedy : m*(m-2*d)*(m-4*d)≤6*r) : m^3≤24*r := by
  have h := Int.mul_nonneg hm (show 0≤3*(m*(m-8*d))+32*d^2 from by
    have a := Int.mul_nonneg hm (show 0≤m-8*d from by omega)
    have b := Int.sq_nonneg d
    omega)
  have eq : m*(3*(m*(m-8*d))+32*d^2)=4*(m*(m-2*d)*(m-4*d))-m^3 := by grind
  rw [eq] at h
  omega

/-- Total mass in heavy bins forces actual disjoint three-pair records. -/
theorem annular_energy {I : Type} (cells : List I) (mass degree triples : I → Int)
    (hm : ∀ i ∈ cells, 0≤mass i)
    (large : ∀ i ∈ cells, 8*degree i≤mass i)
    (count : ∀ i ∈ cells, mass i*(mass i-2*degree i)*(mass i-4*degree i)≤6*triples i) :
    (total mass cells)^3 ≤ (total (fun _ => 1) cells)^2*(24*total triples cells) := by
  have sumc : total (fun i => (mass i)^3) cells ≤ 24*total triples cells := by
    induction cells with
    | nil => simp [total]
    | cons i tl ih =>
      have one := heavy (mass i) (degree i) (triples i) (hm i (.head _))
        (large i (.head _)) (count i (.head _))
      have rest := ih (fun j hj => hm j (.tail _ hj))
        (fun j hj => large j (.tail _ hj)) (fun j hj => count j (.tail _ hj))
      simp only [total]
      omega
  exact Int.le_trans (cubic_mean mass cells hm)
    (Int.mul_le_mul_of_nonneg_left sumc (Int.sq_nonneg _))

end Erdos41.CriticalPairCellEnergy
#print axioms Erdos41.CriticalPairCellEnergy.annular_energy
