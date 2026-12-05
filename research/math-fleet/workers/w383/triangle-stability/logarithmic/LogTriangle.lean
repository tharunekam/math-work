import LogRows
import FormalConjectures.Other.Rule30

namespace Rule30TriangleLog
open Rule30TriangleBand Rule30TriangleSum Rule30LeftClocks

def periodLimit (s : Nat) := 2^(s+8)
def prefixWidth (s : Nat) := 6*s*(2*periodLimit s+1)+8
def burnIn (s : Nat) := (prefixWidth s+1)*periodLimit s

theorem log_defects (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (s N : Nat) :
    3*s*(N-burnIn s)≤defects x N := by
  classical
  let v:=fun (j t : Nat)=>x t ((j:Int)-2-(t:Int))
  have base (t : Nat) : v 0 t=false ∧ v 1 t=false := by
    constructor <;> apply Rule30SevenWedge.white_left x law left <;> omega
  have chain : Chain v := by
    intro j t
    dsimp [v]
    rw [law,show ((j+2:Nat):Int)-2-((t+1:Nat):Int)-1=(j:Int)-2-(t:Int) by omega,
      show ((j+2:Nat):Int)-2-((t+1:Nat):Int)=((j+1:Nat):Int)-2-(t:Int) by omega,
      show ((j+1:Nat):Int)-2-(t:Int)+1=((j+2:Nat):Int)-2-(t:Int) by omega]
  have coord (t j : Nat) : v (j+2) t=moving x t j := by
    unfold moving
    dsimp [v]
    rw [show ((j+2:Nat):Int)-2=(j:Int) by omega]
  let P:=periodLimit s
  let J:=prefixWidth s
  let A:=J*P
  let f:=fun t=>win (clipped x t) 0 J
  have ageEq : burnIn s=A+P := by dsimp [burnIn,A,J,P]; ring
  have finish (p : Nat) (cap : p≤P) (hit : ∀t,A≤t → 6*s≤f t+f (t+p)) :
      3*s*(N-burnIn s)≤defects x N := by
    have a:=time_pairs f (6*s) A p N hit
    have le : N-burnIn s≤N-(A+p) := by rw [ageEq]; omega
    have b:=Nat.mul_le_mul_left (6*s) le
    have c : 6*s*(N-burnIn s)≤2*totalN f N := le_trans b a
    rw [show 6*s*(N-burnIn s)=2*(3*s*(N-burnIn s)) by ring] at c
    change 2*(3*s*(N-burnIn s))≤2*slab (clipped x) 0 J N at c
    have d:=slab_in_cone x J N
    omega
  by_cases high : s+8≤(jumps v J).card
  · obtain ⟨h,le,level⟩:=first_count v J (s+8) high
    have period : clock v h=P := by simpa [clock_exact_count,level,P,periodLimit]
    apply finish 0 (Nat.zero_le _)
    intro t old
    have z:=high_rows x law v base chain coord s J P h t le level period old
    change 6*s≤win (clipped x t) 0 J+win (clipped x (t+0)) 0 J
    rw [Nat.add_zero]
    omega
  · let p:=clock v J
    have cap : p≤P := by
      change clock v J≤2^(s+8)
      rw [clock_exact_count]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply finish p cap
    intro t old
    exact low_rows x law v base chain coord (6*s) P J t (Nat.le_refl _) cap old

theorem log_triangle_charge (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (s N : Nat) :
    12*(s:Int)*((N-burnIn s:Nat):Int)≤30*(5*(mass x N:Int)-2*(N:Int)^2)+464*(N:Int)+105 := by
  have b:=triangle_charge x law N
  have d : 3*(s:Int)*((N-burnIn s:Nat):Int)≤(defects x N:Int) := by
    exact_mod_cast (log_defects x law left s N)
  nlinarith only [b,d]

end Rule30TriangleLog

namespace Rule30
open Rule30TriangleLog Rule30TriangleSum

theorem singleton_log_triangle (s N : Nat) :
    12*(s:Int)*((N-burnIn s:Nat):Int)≤30*(5*(mass state N:Int)-2*(N:Int)^2)+464*(N:Int)+105 := by
  apply log_triangle_charge state (fun _ _=>rfl) _ s N
  intro j hj
  change decide (j=0)=false
  simp [ne_of_lt hj]

end Rule30
#print axioms Rule30TriangleLog.log_defects
#print axioms Rule30TriangleLog.log_triangle_charge
#print axioms Rule30.singleton_log_triangle
