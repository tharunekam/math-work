import lemmas.Channel3125
import SunDensityMap
import SunIdempotentPower

namespace SunMinimum250

open SunChannel3125 (C M value)

def D : Nat := M/81
def Q : Nat := M/18
def r : Nat := (C-62581)/18
def input (m : Nat) : Nat := C+81*(m-1)

/-- Exact arithmetic of the original CRT progression. -/
theorem constants :
    81*D=M ∧ 18*Q=M ∧ C=62581+18*r ∧ 1<D ∧
    D%9=8 ∧ D%8=0 ∧ Q%8=4 ∧ r%8=1 ∧ r%4=1 ∧ r.gcd Q=1 ∧ (9:Nat).gcd D=1 := by
  decide +kernel

private theorem mul_congr {a b m : Nat} (h : a%m=b%m) (x : Nat) :
    x*a%m=x*b%m := by rw [Nat.mul_mod x a,h,← Nat.mul_mod]

/-- Nine has a positive return exponent for this exact modulus. -/
theorem period : ∃ T, 0<T ∧ T≤D ∧ 9^T%D=1 := by
  have one : 1<D := constants.2.2.2.1
  obtain ⟨T,hT,le,idem⟩ := SunIdempotentPower.exists_bounded 9 D (by omega)
  let z := (D+1)/9
  have iz : (9*z)%D=1 := by decide +kernel
  have invert : (9^T*z^T)%D=1 := by
    rw [←Nat.mul_pow,Nat.pow_mod,iz,Nat.one_pow,Nat.mod_eq_of_lt one]
  have modOne : (9^T*z^T)%D=1%D := invert.trans (Nat.mod_eq_of_lt one).symm
  refine ⟨T,hT,le,?_⟩
  calc
    _ = (9^T*1)%D := by simp
    _ = (9^T*(9^T*z^T))%D := mul_congr modOne.symm _
    _ = (z^T*(9^T*9^T))%D := by congr 1 <;> ac_rfl
    _ = (z^T*9^T)%D := mul_congr idem _
    _ = 1 := by rwa [Nat.mul_comm]

/-- Each lifted source lands on the canonical 35-blocker channel. -/
theorem in_channel {G : Nat} (hG : G%D=1) (k j : Nat) :
    ∃ t, input (D*k+G^j)=value t := by
  have one : 1<D := constants.2.2.2.1
  have hpow : G^j%D=1 := by rw [Nat.pow_mod,hG,Nat.one_pow,Nat.mod_eq_of_lt one]
  let v := G^j/D
  have expansion : 1+D*v=G^j := by simpa [v,hpow] using Nat.mod_add_div (G^j) D
  refine ⟨k+v,?_⟩
  unfold input SunChannel3125.value
  have linear : D*k+G^j-1=D*(k+v) := by rw [←expansion,Nat.mul_add];omega
  rw [linear,←Nat.mul_assoc,constants.1]

private theorem first_square (T j : Nat) : (3^(2+T*j))^2=81*(9^T)^j := by
  rw [Nat.pow_add 3 2 (T*j),Nat.mul_pow]
  change 81*(3^(T*j))^2=_
  rw [←Nat.pow_mul, Nat.mul_comm (T*j) 2, Nat.pow_mul 3 2 (T*j)]
  change 81*9^(T*j)=_
  rw [Nat.pow_mul]

/-- A concrete first restricted root and second root 250 give the lifted input. -/
theorem realize {T j k x y : Nat} (hS : r+Q*k=x^2+y^2) :
    ∃ u v : Nat, input (D*k+(9^T)^j)=(3^(2+T*j))^2+250^2+u^2+v^2 := by
  obtain ⟨u,v,huv⟩ := SunDensityMap.double_norm x y
  refine ⟨3*u,3*v,?_⟩
  have norm : (3*u)^2+(3*v)^2=18*(r+Q*k) := by
    rw [hS,Nat.mul_pow,Nat.mul_pow]
    grind
  have scale : 81*(D*k)=18*(Q*k) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,constants.1,constants.2.1]
  have positive : 0<(9^T)^j := Nat.pow_pos (Nat.pow_pos (by decide))
  have addBack : input (D*k+(9^T)^j)+81 = C+81*(D*k+(9^T)^j) := by
    unfold input
    omega
  rw [Nat.mul_add,scale] at addBack
  have c := constants.2.2.1
  rw [first_square]
  omega

/-- Every representation at this input has second restricted root at least 250. -/
def LowerBound (n : Nat) : Prop :=
  ∀ a b c d x y : Nat, n=(2^a*3^b)^2+(2^c*5^d)^2+x^2+y^2 → 250≤2^c*5^d

theorem channel_lower_bound (t : Nat) : LowerBound (value t) := by
  intro a b c d x y he
  by_cases hs : 2^c*5^d<3125
  · obtain ⟨_,rfl,rfl⟩ := SunChannel3125.small_representation_exponents t a b c d x y he hs
    decide
  · omega

/-- The minimum second root is exactly 250, attained with first root 3^(2+T*j). -/
theorem attains {T j k x y : Nat} (_hT : 0<T) (hG : (9^T)%D=1) (hS : r+Q*k=x^2+y^2) :
    ∃ t u v : Nat, input (D*k+(9^T)^j)=value t ∧
      input (D*k+(9^T)^j)=(3^(2+T*j))^2+250^2+u^2+v^2 ∧
      LowerBound (input (D*k+(9^T)^j)) := by
  obtain ⟨t,eq⟩ := in_channel hG k j
  obtain ⟨u,v,rep⟩ := realize (T:=T) (j:=j) hS
  exact ⟨t,u,v,eq,rep,eq ▸ channel_lower_bound t⟩

/-- Distinct source powers give different first restricted roots. -/
theorem first_root_strict {T i j : Nat} (hT : 0<T) (lt : i<j) :
    3^(2+T*i)<3^(2+T*j) := by
  apply Nat.pow_lt_pow_right (by decide : 1<3)
  have h := Nat.mul_lt_mul_of_pos_left lt hT
  omega

theorem input_strict {a b : Nat} (ha : 0<a) (lt : a<b) : input a<input b := by
  unfold input
  omega

/-- One positive exponent T works for every index, source norm, and power j. -/
theorem all_sources :
    ∃ T, 0<T ∧ T≤D ∧ ∀ j k x y : Nat, r+Q*k=x^2+y^2 →
      ∃ t u v : Nat, input (D*k+(9^T)^j)=value t ∧
        input (D*k+(9^T)^j)=(3^(2+T*j))^2+250^2+u^2+v^2 ∧
        LowerBound (input (D*k+(9^T)^j)) := by
  obtain ⟨T,hT,le,hG⟩ := period
  exact ⟨T,hT,le,fun _ _ _ _ hS => attains hT hG hS⟩

end SunMinimum250
