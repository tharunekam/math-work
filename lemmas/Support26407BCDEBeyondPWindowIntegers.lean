prelude
import Support26407BCDEBeyondPWindow

namespace Support26407BCDEBeyondPWindowIntegers
open Support26407BCDEBeyondPWindow Repeated41TailEulerOvershoot Support26407PredecessorForcing

/-- After reduction, the ordinary Euler ratio to two is num / (num + defect).
The three bounds bracket the smaller exceptional integer and bound the larger. -/
structure Bounds where
  scale : Nat
  num : Nat
  defect : Nat
  lower : Nat
  upper : Nat
  cap : Nat

def bounds (K : List Nat) : Bounds :=
  let n := numerator K
  let b := 2*K.prod
  let s := n.gcd b
  let num := n/s
  let defect := (b-n)/s
  let lower := num/defect+1
  let upper := 3*num/defect
  let cap := num*(upper+1)/(defect*lower-num)
  ⟨s,num,defect,lower,upper,cap⟩

structure Checked (K : List Nat) (c : Bounds) : Prop where
  positive : 0<c.num
  scalePositive : 0<c.scale
  numeratorEq : numerator K = c.num*c.scale
  denominatorEq : 2*K.prod = (c.num+c.defect)*c.scale
  coprime : Nat.Coprime c.num c.defect
  lowerSmall : c.defect*(c.lower-1) ≤ c.num
  upperSmall : 3*c.num < c.defect*(c.upper+1)
  upperLarge : c.num*(c.upper+1) < (c.defect*c.lower-c.num)*(c.cap+1)
  tooSmall : c.upper*c.cap < c.num

private theorem ordered_impossible {K : List Nat} {c : Bounds} (cert : Checked K c)
    {u v : Nat} (hu : 0<u) (small : u≤v)
    (eq : c.defect*u*v = c.num*(u+v+1)) : False := by
  have hv : 0<v := by omega
  have leanLow : c.num < c.defect*u := Nat.lt_of_mul_lt_mul_right (a := v) (by
    rw [eq]
    apply Nat.mul_lt_mul_of_pos_left _ cert.positive
    omega)
  have leanHigh : c.defect*u ≤ 3*c.num := Nat.le_of_mul_le_mul_right (c := v) (by
    rw [eq]
    calc
      c.num*(u+v+1) ≤ c.num*(3*v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl) hv
  have lowerU : c.lower ≤ u := by
    by_cases h : u < c.lower
    · have cmp := Nat.mul_le_mul_left c.defect (by omega : u ≤ c.lower-1)
      have := cert.lowerSmall
      omega
    · omega
  have upperU : u ≤ c.upper := by
    by_cases h : c.upper < u
    · have cmp := Nat.mul_le_mul_left c.defect (by omega : c.upper+1 ≤ u)
      have := cert.upperSmall
      omega
    · omega
  have res : (c.defect*u-c.num)*v = c.num*(u+1) := by
    rw [Nat.sub_mul, eq]
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  have capV : v ≤ c.cap := by
    by_cases h : c.cap < v
    · have compare := Nat.mul_le_mul
          (Nat.sub_le_sub_right (Nat.mul_le_mul_left c.defect lowerU) c.num)
          (by omega : c.cap+1 ≤ v)
      have top := Nat.mul_le_mul_left c.num (by omega : u+1 ≤ c.upper+1)
      have certificate := cert.upperLarge
      omega
    · omega
  have dv : c.num ∣ c.defect*(u*v) :=
    ⟨u+v+1, by simpa only [Nat.mul_assoc] using eq⟩
  have floorUV := Nat.le_of_dvd (Nat.mul_pos hu hv) (cert.coprime.dvd_of_dvd_mul_left dv)
  have ceilUV := Nat.mul_le_mul upperU capV
  have contradiction := cert.tooSmall
  omega

/-- Integer exceptional factors imply that the reduced numerator divides uv.
If the bounds certificate gives uv less than that numerator, balance is impossible. -/
theorem reject {K : List Nat} {c : Bounds} (cert : Checked K c)
    {u v : Nat} (hu : 0<u) (hv : 0<v) :
    (u+1)*(v+1)*numerator K ≠ 2*u*v*K.prod := by
  intro bal
  have reduced : (u+1)*(v+1)*c.num = (u*v)*(c.num+c.defect) := by
    apply Nat.mul_right_cancel cert.scalePositive
    calc
      _ = (u+1)*(v+1)*(c.num*c.scale) := by ac_rfl
      _ = (u*v)*((c.num+c.defect)*c.scale) := by
        rw [← cert.numeratorEq, ← cert.denominatorEq, bal]
        ac_rfl
      _ = _ := by ac_rfl
  have eq : c.defect*u*v = c.num*(u+v+1) := by
    apply Nat.add_right_cancel (m := c.num*(u*v))
    calc
      _ = (u*v)*(c.num+c.defect) := by simp only [Nat.mul_add]; ac_rfl
      _ = _ := reduced.symm
      _ = _ := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; ac_rfl
  by_cases h : u≤v
  · exact ordered_impossible cert hu h eq
  · apply ordered_impossible cert hv (show v≤u by omega)
    calc
      _ = c.defect*u*v := by ac_rfl
      _ = _ := eq
      _ = _ := by rw [Nat.add_comm u v]

theorem checkedA : Checked setA (bounds setA) := by constructor <;> decide +kernel
theorem checkedB : Checked setB (bounds setB) := by constructor <;> decide +kernel

theorem no_supportA {u v seed : Nat} : ¬Support setA u v seed := by
  intro h
  exact reject checkedA (Nat.lt_of_lt_of_le (by decide +kernel) h.binaryFloor)
    (Nat.lt_of_lt_of_le (by decide +kernel) h.otherFloor) h.balance

theorem no_supportB {u v seed : Nat} : ¬Support setB u v seed := by
  intro h
  exact reject checkedB (Nat.lt_of_lt_of_le (by decide +kernel) h.binaryFloor)
    (Nat.lt_of_lt_of_le (by decide +kernel) h.otherFloor) h.balance

#print axioms reject
#print axioms no_supportA
#print axioms no_supportB
end Support26407BCDEBeyondPWindowIntegers
