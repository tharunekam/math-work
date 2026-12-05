module
prelude
public import RationalFloorOrder

@[expose] public section
namespace Erdos41.RationalGapWalk

def mass (p q D e : Nat) := q^e*p^(D-e)

def cap (p q K : Nat) : Nat → Nat → Nat
  | 0,d => d
  | k+1,d => cap p q K k ((p*q)*d+(2*K)*q)

theorem cap_mono (p q K k a b : Nat) (le : a≤b) : cap p q K k a≤cap p q K k b := by
  induction k generalizing a b with
  | zero => exact le
  | succ k ih => exact ih _ _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)

theorem cap_ge (p q K k a : Nat) (hp : 0<p) (hq : 0<q) : a≤cap p q K k a := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have e : a≤(p*q)*a := by simpa using Nat.mul_le_mul_right a (Nat.mul_pos hp hq)
    exact Nat.le_trans (Nat.le_trans e (Nat.le_add_right _ _)) (ih _)

theorem mass_mono (p q D d e : Nat) (pq : q≤p) (de : d≤e) (eD : e≤D) :
    mass p q D e≤mass p q D d := by
  have restore : e=d+(e-d) := (Nat.add_sub_of_le de).symm
  have drop : D-d=(e-d)+(D-e) := by omega
  have a : q^e=q^d*q^(e-d) := (congrArg (fun x => q^x) restore).trans (Nat.pow_add ..)
  have b : p^(D-d)=p^(e-d)*p^(D-e) := (congrArg (fun x => p^x) drop).trans (Nat.pow_add ..)
  unfold mass
  rw [a,b,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pq _))

theorem crosses (p q U : Nat) (hq : 0<q) (hp : q<p) :
    U*q^(U*q)≤p^(U*q) := by
  apply Nat.le_of_mul_le_mul_left (c:=q) _ hq
  have step := RationalFloorOrder.linear_growth p q hp (U*q)
  calc
    q*(U*q^(U*q)) = (U*q)*q^(U*q) := by ac_rfl
    _ ≤ (q+U*q)*q^(U*q) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    _ ≤ _ := step

/-- A linear gap in the previous denominator exponent suffices uniformly
over every signed coefficient pattern of the specified length. -/
theorem far (p q K d e : Nat) (hq : 0<q) (hp : q<p)
    (gap : (p*q)*d+(2*K)*q≤e) : (2*K)*q^e≤p^(e-d) := by
  let T:=p*q
  let S:=(2*K)*q
  let t:=e-(T*d+S)
  have positive : 0<T := Nat.mul_pos (Nat.lt_trans hq hp) hq
  have ren : e=T*d+S+t := (Nat.add_sub_of_le gap).symm
  have ts : T=(T-1)+1 := by omega
  have pd : p^T=p^(T-1)*p := (congrArg (fun n => p^n) ts).trans (Nat.pow_succ ..)
  have block : q^T≤p^(T-1) := by
    have grow := crosses p q p hq hp
    change p*q^T≤p^T at grow
    rw [pd,Nat.mul_comm _ p] at grow
    exact Nat.le_of_mul_le_mul_left grow (Nat.lt_trans hq hp)
  have jump : T*d=(T-1)*d+d := by
    calc
      _ = ((T-1)+1)*d := congrArg (fun n => n*d) ts
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  have drop : e-d=(T-1)*d+S+t := by omega
  have qpow : q^e=(q^T)^d*q^S*q^t := by rw [ren,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  have ppow : p^(e-d)=(p^(T-1))^d*p^S*p^t := by rw [drop,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  rw [qpow,ppow]
  calc
    _ = ((q^T)^d*((2*K)*q^S))*q^t := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left block _) (crosses p q (2*K) hq hp))
      (Nat.pow_le_pow_left (Nat.le_of_lt hp) _)


end Erdos41.RationalGapWalk
#print axioms Erdos41.RationalGapWalk.far
