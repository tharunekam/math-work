prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Data.List.Lemmas

/-!
Finite arithmetic for the low-rank 13313/39937 cases.
Sources are kept distinct by the no-two-sources lemma. The numerical
declarations are independent of primality and of the registered UP telescope.
-/
namespace E1052LowRankDyadic

def squareResidue (a m : Nat) : Nat → Nat
  | 0 => a % m
  | t+1 => let x := squareResidue a m t; (x*x) % m

theorem squareResidue_eq (a m t : Nat) : squareResidue a m t = a^(2^t)%m := by
  induction t with
  | zero => simp [squareResidue]
  | succ t ih =>
    simp only [squareResidue,ih,Nat.pow_succ 2 t,Nat.pow_mul,Nat.pow_two]
    exact (Nat.mul_mod _ _ _).symm

theorem disjoint_sources {q a b ambient : Nat} (simple : ¬ q*q ∣ ambient)
    (separate : a*b ∣ ambient) (h₁ : q ∣ a) (h₂ : q ∣ b) : False :=
  simple (Nat.dvd_trans (Nat.mul_dvd_mul h₁ h₂) separate)

def A : Nat := 13313
def B : Nat := 39937
def F : Nat := 1238926361552897
def P : Nat := 93461639715357977769163558199606896584051237541638188580280321
def X : Nat := 10321
def Y : Nat := 2^3328+1
def NA : Nat := (A^64+1)/2
def NB : Nat := (B^64+1)/2
def C : Nat := Y/((2^256+1)*A*B)
def pool : List Nat := [3, 5, 7, 19, 31, 223, 607, 3967, 19423, 20641, 41281, 79873, 82561, 82567, 126943, 131071, 155383, 165133, 330271, 524287, 852031, 1048573, 1321063, 3408127, 4194271, 6816253, 10568671, 13632511, 16248703, 17811901, 33554167, 35623801, 109059967, 109060087, 169096063, 218120191, 549613891, 1073733343, 1352768503, 2079833983, 2147477503, 2147483647, 3489922783, 3489923071, 5091590143, 5671551007, 6979846141, 12759711751, 13959692281, 17587644511, 27919382527, 27919384561, 33097822063, 35175289021, 43285741567, 55838764543, 83753719801, 105519261823, 109070346367, 140689062781, 167505342457, 281396987503, 281401982431, 408305664127, 446710120447, 670029758407, 844154094583, 893419249663, 893420240893, 893420305951]
def D : Nat := pool.foldl (· * ·) 1

def terminal (a m t : Nat) := Nat.gcd m (squareResidue a m t + m - 1)

set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem exact_lengths : NA < 2^876 ∧ NB < 2^978 ∧ Y < 2^3329 ∧ D < 2^1814 := by
  decide +kernel

theorem F_NA : terminal F NA 876 = 1 := by decide +kernel
theorem F_NB : terminal F NB 978 = 1 := by decide +kernel
theorem F_Y : terminal F Y 3329 = 1 := by decide +kernel
theorem P_NA : terminal P NA 876 = 1 := by decide +kernel
theorem P_NB : terminal P NB 978 = 1 := by decide +kernel
theorem P_Y : terminal P Y 3329 = 1 := by decide +kernel
theorem X_NA : terminal X NA 876 = 1 := by decide +kernel
theorem X_NB : terminal X NB 978 = 1 := by decide +kernel
theorem X_Y : terminal X Y 3329 = 1 := by decide +kernel

theorem marked_X : terminal F X 14 = 1 ∧ terminal P X 14 = 1 := by decide +kernel

theorem primary_pool :
    terminal F D 1814 = 15 ∧ terminal P D 1814 = 105 ∧ terminal X D 1814 = 15 := by
  decide +kernel

theorem fixed_pool : Nat.gcd D NA = 1 ∧ Nat.gcd D NB = 1 ∧ Nat.gcd D C = 1 := by
  decide +kernel

theorem small_indices :
    squareResidue F 5 1 = 4 ∧ squareResidue F 17 2 = 16 ∧
    squareResidue F 929 4 = 928 ∧ squareResidue F 257 5 = 256 ∧
    squareResidue P 16001 6 = 16000 ∧ squareResidue P 769 7 = 768 := by
  decide +kernel

def K (base s : Nat) := (base^(2^s)+3)/4

theorem finite_secondary :
    Nat.gcd D (K F 3) = 1 ∧ Nat.gcd D (K F 4) = 7 ∧ Nat.gcd D (K F 5) = 31 ∧
    D < K F 6 ∧ D < K P 8 ∧ D < K X 9 := by
  decide +kernel

#print axioms squareResidue_eq
#print axioms disjoint_sources
#print axioms F_Y
#print axioms P_Y
#print axioms X_Y
#print axioms primary_pool
#print axioms fixed_pool
#print axioms small_indices
#print axioms finite_secondary
end E1052LowRankDyadic
