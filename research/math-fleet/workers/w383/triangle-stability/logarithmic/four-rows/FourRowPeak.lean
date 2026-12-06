import FourRowSums
import SingleRowDefects

namespace Rule30FourRows
open Rule30TriangleLog Rule30TriangleSum

theorem four_peak (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int,z<0 → x 0 z=false) (s t : Nat) (old : rowThreshold s≤t) :
    ∃d : Nat,d<4 ∧ 6*(s:Int)-100≤14*rowExcess x (t+d) := by
  have localCharge:=four_row_excess x law t
  have enough : 3*(s:Int)≤(badRow x t:Int) := by exact_mod_cast (row_defect_log x law left s t old)
  apply Classical.byContradiction
  intro missing
  have below (d : Nat) (hd : d<4) : 14*rowExcess x (t+d)<6*(s:Int)-100 := by
    apply Classical.byContradiction
    intro high
    exact missing ⟨d,hd,by omega⟩
  have a:=below 0 (by decide)
  have b:=below 1 (by decide)
  have c:=below 2 (by decide)
  have d:=below 3 (by decide)
  rw [Nat.add_zero] at a
  omega

private theorem white_budget (f : Int → Bool) (a : Int) (n : Nat) :
    spanN (fun z=>FourStrip.white (f z)) a n≤n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have one : FourStrip.white (f (a+(n:Int)))≤1 := by cases f (a+(n:Int)) <;> decide
    change spanN (fun z=>FourStrip.white (f z)) a n+FourStrip.white (f (a+(n:Int)))≤n+1
    omega

private theorem excess_bounds (x : Nat → Int → Bool) (t : Nat) :
    -2*(2*(t:Int)+1)≤rowExcess x t ∧ rowExcess x t≤3*(2*(t:Int)+1) := by
  have w:=white_budget (x t) (-(t:Int)) (2*t+1)
  change massRow x t≤2*t+1 at w
  unfold rowExcess
  omega

private theorem total_excess (x : Nat → Int → Bool) (n : Nat) :
    totalI (rowExcess x) n=5*(mass x n:Int)-2*(n:Int)^2 := by
  induction n with
  | zero => simp [totalI,mass,totalN]
  | succ n ih =>
    change totalI (rowExcess x) n+rowExcess x n =
      5*((mass x n+massRow x n:Nat):Int)-2*(n.succ:Int)^2
    rw [ih,Int.ofNat_add]
    unfold rowExcess
    push_cast
    ring

theorem optimal_triangle_charge (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1))) (N : Nat) :
    2*(defects x N:Int)≤14*(5*(mass x N:Int)-2*(N:Int)^2)+202*(N:Int)+175 := by
  have sum (n : Nat) : 2*(defects x n:Int)≤14*totalI (rowExcess x) n+
      10*(rowExcess x n-rowExcess x 0)+5*(rowExcess x (n+1)-rowExcess x 1)+
      2*(rowExcess x (n+2)-rowExcess x 2)+100*(n:Int) := by
    induction n with
    | zero => simp [defects,totalN,totalI]
    | succ n ih =>
      have one:=four_row_excess x law n
      change 2*((defects x n+badRow x n:Nat):Int)≤14*(totalI (rowExcess x) n+rowExcess x n)+
        10*(rowExcess x (n+1)-rowExcess x 0)+5*(rowExcess x (n+2)-rowExcess x 1)+
        2*(rowExcess x (n+3)-rowExcess x 2)+100*(n.succ:Int)
      rw [Int.ofNat_add]
      omega
  have base:=sum N
  rw [total_excess] at base
  have low0:=(excess_bounds x 0).1
  have low1:=(excess_bounds x 1).1
  have low2:=(excess_bounds x 2).1
  have top0:=(excess_bounds x N).2
  have top1:=(excess_bounds x (N+1)).2
  have top2:=(excess_bounds x (N+2)).2
  omega

theorem improved_triangle (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int,z<0 → x 0 z=false) (s N : Nat) :
    6*(s:Int)*((N-burnIn s:Nat):Int)≤14*(5*(mass x N:Int)-2*(N:Int)^2)+202*(N:Int)+175 := by
  have d : 3*(s:Int)*((N-burnIn s:Nat):Int)≤(defects x N:Int) := by
    exact_mod_cast (log_defects x law left s N)
  have a:=optimal_triangle_charge x law N
  nlinarith only [a,d]

end Rule30FourRows

namespace Rule30
open Rule30TriangleLog Rule30TriangleSum Rule30FourRows

theorem singleton_four_row_peak (s t : Nat) (old : rowThreshold s≤t) :
    ∃d : Nat,d<4 ∧ 6*(s:Int)-100≤14*rowExcess state (t+d) := by
  apply four_peak state (fun _ _=>rfl) _ s t old
  intro z hz
  change decide (z=0)=false
  simp [ne_of_lt hz]

theorem singleton_improved_triangle (s N : Nat) :
    6*(s:Int)*((N-burnIn s:Nat):Int)≤14*(5*(mass state N:Int)-2*(N:Int)^2)+202*(N:Int)+175 := by
  apply improved_triangle state (fun _ _=>rfl) _ s N
  intro z hz
  change decide (z=0)=false
  simp [ne_of_lt hz]

end Rule30
#print axioms Rule30FourRows.four_peak
#print axioms Rule30FourRows.optimal_triangle_charge
#print axioms Rule30FourRows.improved_triangle
#print axioms Rule30.singleton_four_row_peak
#print axioms Rule30.singleton_improved_triangle
