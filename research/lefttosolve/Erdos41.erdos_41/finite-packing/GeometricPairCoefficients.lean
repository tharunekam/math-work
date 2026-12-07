module

prelude
public import ChargedGeometricCertificate
public import GeometricDilation

@[expose] public section
namespace Erdos41.GeometricPairCoefficients
open IntegerHistogram FiniteRankWeightTest GeometricBinPowers GeometricBinLedger
open CubicGeometricCertificate (binWidth)

abbrev Coefficients := Nat → Nat × Nat

/-- The lower and upper rank-bin labels receive the first and second
coefficients of their offset. Pairs beyond the retained band receive zero. -/
def pair (M : Nat) (W : Nat → Nat) (c : Coefficients) (j k : Nat) : Nat :=
  let d := (j-k)+(k-j)
  if d≤M then (c d).1*(W (min j k))^2+(c d).2*(W (max j k))^2 else 0

theorem symmetric (M : Nat) (W : Nat → Nat) (c : Coefficients) (j k : Nat) :
    pair M W c j k=pair M W c k j := by
  unfold pair
  rw [Nat.add_comm (j-k) (k-j),Nat.min_comm j k,Nat.max_comm j k]

theorem forward (M : Nat) (W : Nat → Nat) (c : Coefficients) (j d : Nat) (dm : d≤M) :
    pair M W c j (j+d)=(c d).1*(W j)^2+(c d).2*(W (j+d))^2 := by
  have diff : (j-(j+d))+((j+d)-j)=d := by omega
  simp only [pair,diff,if_pos dm,Nat.min_eq_left (by omega : j≤j+d),
    Nat.max_eq_right (by omega : j≤j+d)]

private theorem dot (x y a b D : Int) (cost : x^2+y^2≤2*D^2) :
    (x*a+y*b)^2≤2*(D^2*a^2+D^2*b^2) := by
  have identity : (x*a+y*b)^2+(x*b-y*a)^2=(x^2+y^2)*(a^2+b^2) := by grind
  have nonneg := Int.sq_nonneg (x*b-y*a)
  have bound := Int.mul_le_mul_of_nonneg_right cost
    (Int.add_nonneg (Int.sq_nonneg a) (Int.sq_nonneg b))
  have mul : 2*D^2*(a^2+b^2)=2*(D^2*a^2+D^2*b^2) := by grind
  omega

private theorem natural_dot (x y a b D : Nat) (cost : x^2+y^2≤2*D^2) :
    ((x*a^2+y*b^2:Nat):Int)^2≤2*(((D^2*a^4:Nat):Int)+((D^2*b^4:Nat):Int)) := by
  have paid : (x:Int)^2+(y:Int)^2≤2*(D:Int)^2 := by
    have two : ((2:Nat):Int)=2 := rfl
    simpa only [cast_pow,cast_add,cast_mul,two] using Int.ofNat_le.mpr cost
  have h := dot (x:Int) (y:Int) ((a:Int)^2) ((b:Int)^2) (D:Int) paid
  simp only [cast_pow,cast_add,cast_mul]
  have aa : ((a:Int)^2)^2=(a:Int)^4 := by grind
  have bb : ((b:Int)^2)^2=(b:Int)^4 := by grind
  simpa only [aa,bb] using h

theorem budget (M D : Nat) (W : Nat → Nat) (c : Coefficients)
    (cost : ∀d≤M,(c d).1^2+(c d).2^2≤2*D^2) (j k : Nat) :
    (pair M W c j k:Int)^2≤2*(((D^2*(W j)^4:Nat):Int)+((D^2*(W k)^4:Nat):Int)) := by
  let d := (j-k)+(k-j)
  by_cases dm : d≤M
  · have h := natural_dot (c d).1 (c d).2 (W (min j k)) (W (max j k)) D (cost d dm)
    by_cases ord : j≤k
    · simpa only [pair,show (j-k)+(k-j)=d from rfl,if_pos dm,Nat.min_eq_left ord,Nat.max_eq_right ord] using h
    · have ko : k≤j := by omega
      simp only [pair,show (j-k)+(k-j)=d from rfl,if_pos dm,Nat.min_eq_right ko,Nat.max_eq_left ko]
      simpa only [Nat.min_eq_right ko,Nat.max_eq_left ko,Int.add_comm] using h
  · have z : pair M W c j k=0 := by change (if d≤M then _ else 0)=0; rw [if_neg dm]
    rw [z]
    have a := Int.natCast_nonneg (D^2*(W j)^4)
    have b := Int.natCast_nonneg (D^2*(W k)^4)
    omega

theorem charge_mass (D J : Nat) (K W : Nat → Nat) :
    ChargedGeometricCertificate.chargeMass J K (fun j => D^2*(W j)^4)=
      ((D^2:Nat):Int)*CubicGeometricCertificate.quartic J K W := by
  unfold ChargedGeometricCertificate.chargeMass CubicGeometricCertificate.quartic
  rw [←FiniteWindowDuality.total_left]
  apply FiniteRankWeightTest.total_congr
  intro j _
  simp only [cast_mul,cast_pow]
  ac_rfl

end Erdos41.GeometricPairCoefficients
#print axioms Erdos41.GeometricPairCoefficients.budget
#print axioms Erdos41.GeometricPairCoefficients.charge_mass
