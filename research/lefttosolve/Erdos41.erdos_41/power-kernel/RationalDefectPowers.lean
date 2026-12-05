module
prelude
public import RationalPowerEndpoints

@[expose] public section
namespace Erdos41.RationalDefectPowers
open RationalPowerEndpoints

def Defect (p q T first : Nat) (a : Nat → Nat) : Prop :=
  ∀ i, first≤i → p*a i≤q*a (i+1)+T ∧ q*a (i+1)≤p*a i+T

theorem increasing (p q T first : Nat) (a : Nat → Nat) (hp : q<p)
    (defect : Defect p q T first a) (start : T<a first) :
    ∀ i, first≤i → T<a i ∧ a i<a (i+1) := by
  have rise (i : Nat) (hi : first≤i) (ht : T<a i) : a i<a (i+1) := by
    have eqn := (defect i hi).1
    have gain := Nat.mul_le_mul_right (a i) hp
    rw [Nat.succ_mul] at gain
    have win : q*a i<q*a (i+1) := by omega
    exact Nat.lt_of_mul_lt_mul_left win
  intro i
  induction i with
  | zero =>
    intro le
    have eq : first=0 := by omega
    subst first
    exact ⟨start,rise 0 le start⟩
  | succ i ih =>
    intro le
    by_cases same : first=i+1
    · have t : T<a (i+1) := same ▸ start
      exact ⟨t,rise _ le t⟩
    · have before:=ih (by omega)
      have t:=Nat.lt_trans before.1 before.2
      exact ⟨t,rise _ le t⟩

private theorem one_step (p q T first : Nat) (a : Nat → Nat) (hp : q<p)
    (defect : Defect p q T first a) (start : T<a first) (i : Nat) (hi : first≤i) :
    p*(a i-T)≤q*(a (i+1)-T) ∧ q*(a (i+1)+T)≤p*(a i+T) := by
  have high:=increasing p q T first a hp defect start i hi
  have old : T+(a i-T)=a i := Nat.add_sub_of_le (Nat.le_of_lt high.1)
  have new_ : T+(a (i+1)-T)=a (i+1) := Nat.add_sub_of_le (by omega)
  have left : p*T+p*(a i-T)=p*a i := by rw [←Nat.mul_add,old]
  have right : q*T+q*(a (i+1)-T)=q*a (i+1) := by rw [←Nat.mul_add,new_]
  have gain:=Nat.mul_le_mul_right T hp
  have ds:=defect i hi
  rw [Nat.succ_mul] at gain
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem telescope (p q T first : Nat) (a : Nat → Nat) (hp : q<p)
    (defect : Defect p q T first a) (start : T<a first) (i k : Nat) (hi : first≤i) :
    p^k*(a i-T)≤q^k*(a (i+k)-T) ∧ q^k*(a (i+k)+T)≤p^k*(a i+T) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have next := one_step p q T first a hp defect start (i+k) (by omega)
    constructor
    · calc
        _ = p*(p^k*(a i-T)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ p*(q^k*(a (i+k)-T)) := Nat.mul_le_mul_left _ ih.1
        _ = q^k*(p*(a (i+k)-T)) := by ac_rfl
        _ ≤ q^k*(q*(a (i+k+1)-T)) := Nat.mul_le_mul_left _ next.1
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
    · calc
        _ = q^k*(q*(a (i+k+1)+T)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ q^k*(p*(a (i+k)+T)) := Nat.mul_le_mul_left _ next.2
        _ = p*(q^k*(a (i+k)+T)) := by ac_rfl
        _ ≤ p*(p^k*(a i+T)) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- The final observation a_D gives a rational amplitude shared by all
earlier terms, with a uniform absolute error T. -/
theorem compare (p q T : Nat) (a : Nat → Nat) (hp : q<p) (defect : Defect p q T 0 a)
    (start : T<a 0) (D i : Nat) (iD : i≤D) :
    p^D*a i≤a D*weight p q D i+T*p^D ∧
    a D*weight p q D i≤p^D*a i+T*p^D := by
  have both := telescope p q T 0 a hp defect start i (D-i) (Nat.zero_le _)
  have join := Nat.add_sub_of_le iD
  rw [join] at both
  have down:=Nat.mul_le_mul_left (p^i) (Nat.le_trans both.1
    (Nat.mul_le_mul_left _ (Nat.sub_le (a D) T)))
  have up:=Nat.mul_le_mul_left (p^i) (Nat.le_trans
    (Nat.mul_le_mul_left (q^(D-i)) (Nat.le_add_right (a D) T)) both.2)
  have combine : p^i*p^(D-i)=p^D := (Nat.pow_add ..).symm.trans (congrArg (fun k => p^k) join)
  have together : p^i*(q^(D-i)*a D)=a D*weight p q D i := by simp only [weight]; ac_rfl
  rw [←Nat.mul_assoc,combine,together] at down
  rw [together,←Nat.mul_assoc,combine,Nat.mul_add] at up
  have enough := (increasing p q T 0 a hp defect start i (Nat.zero_le _)).1
  have recover : p^D*(a i-T)+T*p^D=p^D*a i := by
    rw [Nat.mul_comm T,←Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt enough)]
  constructor
  · rw [←recover]
    exact Nat.add_le_add_right down _
  · simpa only [Nat.mul_comm T] using up

theorem amplitude_lower (p q T : Nat) (a : Nat → Nat) (hp : q<p)
    (defect : Defect p q T 0 a) (start : T<a 0) (D : Nat) :
    p^D≤a D*q^D := by
  have bound := (telescope p q T 0 a hp defect start 0 D (Nat.zero_le _)).1
  rw [Nat.zero_add] at bound
  calc
    _ ≤ p^D*(a 0-T) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ q^D*(a D-T) := bound
    _ ≤ q^D*a D := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = _ := Nat.mul_comm ..

end Erdos41.RationalDefectPowers
#print axioms Erdos41.RationalDefectPowers.increasing
#print axioms Erdos41.RationalDefectPowers.telescope
#print axioms Erdos41.RationalDefectPowers.compare
#print axioms Erdos41.RationalDefectPowers.amplitude_lower
