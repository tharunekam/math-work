module
prelude
public import CubicMovingGapRate

@[expose] public section
namespace Erdos41.CubicMovingExponential
open CrossingHorizon CubicGapCharge CubicGapPartition MovingRankTransfer CubicMovingGapRate WideDyadicHarmonic

def exponential (f : Nat → Nat) (T j : Nat) :=
  (972*T*2^(gap f j/(rank j)^2))/rank j

theorem binary (k x : Nat) (kx : k≤x) : 2^(k/2)*(x+1)≤2*2^x := by
  let u := x/2
  have qr := Nat.mod_add_div x 2
  change x%2+2*u=x at qr
  have rem := Nat.mod_lt x (by decide : 0<2)
  have linear : x+1≤2*(u+1) := by omega
  have one := Nat.lt_pow_self (n:=u) (a:=2) (by decide)
  have left := Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_div_right kx : k/2≤u)
  have right := Nat.le_trans linear (Nat.mul_le_mul_left 2 one)
  have prod := Nat.mul_le_mul left right
  have norm : 2^u*(2*2^u)=2*2^(2*u) := by
    rw [show 2*u=u+u by omega,Nat.pow_add]; ac_rfl
  rw [norm] at prod
  exact Nat.le_trans prod (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega)))

theorem dominate (f : Nat → Nat) (K T j : Nat) (big : K*(rank j)^2≤gap f j) :
    2^(K/2)*weight f T j≤exponential f T j := by
  let R := rank j
  let G := gap f j
  let X := G/R^2
  let w := weight f T j
  have rp : 0<R := Nat.succ_pos _
  have square := (show 0<R^2 from Nat.pow_pos rp)
  have kx : K≤X := (Nat.le_div_iff_mul_le square).2 big
  have rem := Nat.mod_lt G square
  have divide := Nat.mod_add_div G (R^2)
  change G%R^2+R^2*X=G at divide
  have ceiling : G≤(X+1)*R^2 := by rw [Nat.succ_mul,Nat.mul_comm X]; omega
  have expBound := Nat.mul_le_mul_right (R^2) (binary K X kx)
  rw [Nat.mul_assoc] at expBound
  have growth := Nat.le_trans (Nat.mul_le_mul_left (2^(K/2)) ceiling) expBound
  have bound : w*R^3≤486*T*G := Nat.div_mul_le_self _ _
  have a := Nat.mul_le_mul_left (2^(K/2)) bound
  have b := Nat.mul_le_mul_left (486*T) growth
  have order : 2^(K/2)*(486*T*G)=(486*T)*(2^(K/2)*G) := by ac_rfl
  rw [order] at a
  have joined := Nat.le_trans a b
  have eq1 : 2^(K/2)*(w*R^3)=(2^(K/2)*w*R)*R^2 := by grind only
  have eq2 : 486*T*(2*2^X*R^2)=(972*T*2^X)*R^2 := by grind only
  rw [eq1,eq2] at joined
  apply (Nat.le_div_iff_mul_le rp).2
  exact Nat.le_of_mul_le_mul_right joined square

/-- The ordinary logarithmic exponential moment, without a gap-size
factor in its weight, grows at least exponentially in the cube root
of the logarithmic rank width. All rows and moving origins are uniform. -/
theorem lower (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (q m N : Nat) (late : 131072^3≤q) (mp : 0<m) (edge : m*2^q≤N) :
    ∃T,0<T ∧ 2^(cutoff q/2)*q*T≤6612480*measure (selected m N (cutoff q) f) (exponential f T) := by
  let K := cutoff q
  let xs := selected m N K f
  obtain ⟨T,tp,first_⟩ := first f inc valid q m N late mp edge
  have dom := CubicGapMoment.measure_mul_le xs (weight f T) (exponential f T) (2^(K/2))
    (fun j hj => dominate f K T j (Nat.le_of_lt (selected_mem.mp hj).2.2))
  have mass := Nat.mul_le_mul_left (2^(K/2)) first_
  have order : 2^(K/2)*(6612480*measure xs (weight f T))=6612480*(2^(K/2)*measure xs (weight f T)) := by ac_rfl
  rw [order,←Nat.mul_assoc (2^(K/2)) q T] at mass
  exact ⟨T,tp,Nat.le_trans mass (Nat.mul_le_mul_left 6612480 dom)⟩

end Erdos41.CubicMovingExponential
#print axioms Erdos41.CubicMovingExponential.dominate
#print axioms Erdos41.CubicMovingExponential.lower
