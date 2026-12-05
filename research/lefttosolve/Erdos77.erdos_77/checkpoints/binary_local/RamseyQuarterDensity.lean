prelude
import RamseyTwoClosures
import RamseyAdjacentCount

namespace Erdos77ExtensionRows

open Erdos77Binary (Cube)
open Erdos77Harris (population two_sided_bound)

private theorem good_word (n r b : Nat) (g : Table) (x : Cube n) (h : admissible n r b g x=true) :
    Avoid (n+1) (extend g n (wordRow n x)) (r+2) (b+2) := by
  unfold admissible at h
  split at h
  · assumption
  · contradiction

/-- A valid star must meet the constraints from both colors. The intersection
conditions apply to the two opposite monotone closures independently. -/
theorem critical_product_density (n r b : Nat) (g : Table) (rp : 0<r) (bp : 0<b)
    (rr : r≤n+1) (br : b≤n+1)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2)) :
    (((n+n:Nat):Int)*((n+n:Nat):Int))*population n (admissible n r b g)≤
      (((n:Int)+1-r)*((n:Int)+1-b))*(2:Int)^n := by
  apply two_sided_bound n r b _ rp bp rr br
  · intro x y hx hy
    obtain ⟨s,sz,_,red⟩:=(critical_pair n r b g _ _ threshold
      (good_word n r b g x hx) (good_word n r b g y hy)).1
    exact ⟨s,sz,red⟩
  · intro x y hx hy
    obtain ⟨s,sz,_,blue⟩:=(critical_pair n r b g _ _ threshold
      (good_word n r b g x hx) (good_word n r b g y hy)).2
    exact ⟨s,sz,blue⟩

/-- If both residual cliques have positive order, at most one quarter of
all possible attachment words can be admissible. -/
theorem critical_quarter (n r b : Nat) (g : Table) (np : 0<n) (rp : 0<r) (bp : 0<b)
    (rr : r≤n+1) (br : b≤n+1)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2)) :
    4*population n (admissible n r b g)≤(2:Int)^n := by
  let N : Int:=n
  let f:=population n (admissible n r b g)
  let M : Int:=(2:Int)^n
  have Np : 0<N := by dsimp [N]; omega
  have Mp : 0<M := Int.pow_pos (by decide)
  have a : N+1-r≤N := by omega
  have d : N+1-b≤N := by omega
  have d0 : 0≤N+1-b := by dsimp [N]; omega
  have p:=Int.le_trans (Int.mul_le_mul_of_nonneg_right a d0) (Int.mul_le_mul_of_nonneg_left d (Int.le_of_lt Np))
  have h:=critical_product_density n r b g rp bp rr br threshold
  have q : ((n+n:Nat):Int)=2*N := by dsimp [N]; omega
  rw [q] at h
  have scale : (2*N)*(2*N)*f=(N*N)*(4*f) := by
    change (2*N)*(2*N)*f=(N*N)*((2*2)*f)
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  change (2*N)*(2*N)*f≤((N+1-r)*(N+1-b))*M at h
  rw [scale] at h
  have comb:=Int.le_trans h (Int.mul_le_mul_of_nonneg_right p (Int.le_of_lt Mp))
  by_cases ok : 4*f≤M
  · exact ok
  · have bad:=Int.mul_lt_mul_of_pos_left (show M<4*f by omega) (Int.mul_pos Np Np)
    omega

/-- The quarter bound controls the ratio of labeled avoider counts between
successive graph orders at the last insertion. -/
theorem adjacent_quarter (n r b : Nat) (np : 0<n) (rp : 0<r) (bp : 0<b) (rr : r≤n+1) (br : b≤n+1)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2)) :
    4*avoidingCount (n+1) (r+2) (b+2)≤(2:Int)^n*avoidingCount n (r+2) (b+2) :=
  adjacent_count_of_row_bound n r b _ _ (fun g => critical_quarter n r b g np rp bp rr br threshold)

/-- Both finite residual factors are preserved in the count of all labeled
avoiders, strengthening the quarter estimate when either exceeds one. -/
theorem adjacent_product (n r b : Nat) (rp : 0<r) (bp : 0<b) (rr : r≤n+1) (br : b≤n+1)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2)) :
    (((n+n:Nat):Int)*((n+n:Nat):Int))*avoidingCount (n+1) (r+2) (b+2)≤
      ((((n:Int)+1-r)*((n:Int)+1-b))*(2:Int)^n)*avoidingCount n (r+2) (b+2) :=
  adjacent_count_of_row_bound n r b _ _ (fun g => critical_product_density n r b g rp bp rr br threshold)

end Erdos77ExtensionRows

#print axioms Erdos77ExtensionRows.critical_product_density
#print axioms Erdos77ExtensionRows.critical_quarter
#print axioms Erdos77ExtensionRows.adjacent_quarter
#print axioms Erdos77ExtensionRows.adjacent_product
