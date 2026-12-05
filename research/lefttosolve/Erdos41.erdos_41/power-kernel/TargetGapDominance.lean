module
prelude
public import TargetGapCertificate

@[expose] public section
namespace Erdos41.TargetGapDominance
open TargetGapCertificate

def weight (F e : Nat) := 2^e*3^(F-e)

/-- Later gaps have decreasing normalized additive weight. -/
theorem weight_le (F a b : Nat) (ab : a≤b) (bf : b≤F) :
    weight F b≤weight F a := by
  induction b with
  | zero =>
    have h : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases ended : a=b+1
    · subst a; exact Nat.le_refl _
    have prev := ih (by omega) (by omega)
    apply Nat.le_trans _ prev
    have diff : F-b=F-(b+1)+1 := by omega
    unfold weight
    rw [diff,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (2^b*3^(F-(b+1)))*2 := by ac_rfl
      _ ≤ (2^b*3^(F-(b+1)))*3 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by ac_rfl

private theorem scaled (c : Config) (s : State) (e F : Nat) (ord : s.gap≤e) (cap : e≤F)
    (pos : 0<margin c s) (stop : far c s e=true) :
    c.numerator*3^F+c.denominator*(opposite c s*weight F e)
      ≤ c.denominator*(s.value.natAbs*3^(F-s.gap)) := by
  have lo := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp pos)
  have plus : c.numerator*3^s.gap+margin c s=c.denominator*s.value.natAbs :=
    Nat.add_sub_of_le lo
  have pow₁ : 3^F=(3:Nat)^s.gap*3^(F-s.gap) :=
    (congrArg (fun k => (3:Nat)^k) (Nat.add_sub_of_le (Nat.le_trans ord cap)).symm).trans
      (Nat.pow_add ..)
  have jump : (e-s.gap)+(F-e)=F-s.gap := by
    rw [Nat.add_comm,Nat.sub_add_sub_cancel cap ord]
  have pow₂ : 3^(F-s.gap)=(3:Nat)^(e-s.gap)*3^(F-e) :=
    (congrArg (fun k => (3:Nat)^k) jump.symm).trans (Nat.pow_add ..)
  have stopped : (opposite c s*2^e*c.denominator)*3^(F-e)≤
      (margin c s*3^(e-s.gap))*3^(F-e) :=
    Nat.mul_le_mul_right _ (of_decide_eq_true stop)
  change c.numerator*3^F+c.denominator*(opposite c s*(2^e*3^(F-e)))≤_
  calc
    _ = (c.numerator*3^s.gap)*3^(F-s.gap)+
          (opposite c s*2^e*c.denominator)*3^(F-e) := by rw [pow₁]; ac_rfl
    _ ≤ (c.numerator*3^s.gap)*3^(F-s.gap)+
          (margin c s*3^(e-s.gap))*3^(F-e) := Nat.add_le_add_left stopped _
    _ = (c.numerator*3^s.gap+margin c s)*3^(F-s.gap) := by
      rw [Nat.add_mul,pow₂]; ac_rfl
    _ = _ := by rw [plus]; ac_rfl

private theorem charge (v : Int) (scale a b : Nat) :
    v.natAbs*scale≤(v*(scale:Nat)+(a:Int)-(b:Int)).natAbs+
      (if 0<v then b else a) := by
  let z : Int := v*(scale:Nat)+(a:Int)-(b:Int)
  by_cases positive : 0<v
  · rw [if_pos positive]
    have h := @Int.le_natAbs z
    have hv := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt positive)
    have g : ((v.natAbs*scale:Nat):Int)=v*(scale:Nat) := by rw [Int.natCast_mul,hv]
    change v.natAbs*scale≤z.natAbs+b
    unfold z at h
    omega
  · rw [if_neg positive]
    have h := @Int.le_natAbs (-z)
    rw [Int.natAbs_neg] at h
    have hv := Int.ofNat_natAbs_of_nonpos (show v≤0 by omega)
    have g : ((v.natAbs*scale:Nat):Int)=-(v*(scale:Nat)) := by
      rw [Int.natCast_mul,hv,Int.neg_mul]
    change v.natAbs*scale≤z.natAbs+a
    unfold z at h
    omega

/-- Exact threshold bound for every extension beyond a certified far gap.
Only the total mass of the opposite-sign suffix enters the hypothesis. -/
theorem far_separates (c : Config) (s : State) (e F a b : Nat)
    (ord : s.gap≤e) (cap : e≤F) (positive : 0<margin c s)
    (stop : far c s e=true)
    (budget : (if 0<s.value then b else a)≤opposite c s*weight F e) :
    c.numerator*3^F≤c.denominator*
      (s.value*((3^(F-s.gap):Nat):Int)+(a:Int)-(b:Int)).natAbs := by
  have lower := scaled c s e F ord cap positive stop
  have use := Nat.mul_le_mul_left c.denominator (charge s.value (3^(F-s.gap)) a b)
  have bounds := Nat.mul_le_mul_left c.denominator budget
  simp only [Nat.mul_add] at use
  omega

end Erdos41.TargetGapDominance
#print axioms Erdos41.TargetGapDominance.far_separates
