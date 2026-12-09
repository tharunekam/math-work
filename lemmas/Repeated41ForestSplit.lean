module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Prod
public import Init.Data.List.Nat.Sum
import Init.Data.Nat.Mod
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases

@[expose] public section
namespace Repeated41ForestSplit

def num (P : List Nat) : Nat := (P.map (· + 1)).prod

def weight (w : Nat → Nat) (P : List Nat) : Nat := (P.map w).sum

theorem num_pos (P : List Nat) : 0 < num P :=
  List.prod_pos_iff_forall_pos_nat.mpr (by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_lt_succ p)

theorem den_le_num (P : List Nat) : P.prod ≤ num P := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    change p * ps.prod ≤ (p+1) * num ps
    exact Nat.mul_le_mul (Nat.le_succ _) ih

private theorem perm_prod {P Q : List Nat} (h : P.Perm Q) : P.prod = Q.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The known primes may occur in any order within a forest. -/
theorem subratio {K R U : List Nat} (h : U.Perm (K++R)) :
    num K * U.prod ≤ num U * K.prod := by
  have den := perm_prod h
  have top := perm_prod (h.map (· + 1))
  unfold num at *
  rw [den, top, List.map_append, List.prod_append, List.prod_append]
  have hh := Nat.mul_le_mul_left ((K.map (·+1)).prod * K.prod) (den_le_num R)
  simpa [num,Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

/-- Each successor supplies its powers of 2 and 41 and its ordinary children. -/
theorem successor_product {w v : Nat → Nat} {children : Nat → List Nat} (P : List Nat)
    (row : ∀ p ∈ P, p+1 = 2^(w p)*41^(v p)*(children p).prod) :
    num P = 2^(weight w P) * 41^(weight v P) * (P.flatMap children).prod := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    have head := row p (List.mem_cons_self ..)
    have tail := ih (fun q hq => row q (List.mem_cons_of_mem _ hq))
    change (p+1) * num ps = 2^(w p + weight w ps) * 41^(v p + weight v ps) *
      (children p ++ ps.flatMap children).prod
    rw [head, tail, Nat.pow_add, Nat.pow_add, List.prod_append]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Exact cancellation inside a forest. Its roots and the lists of children together
cover every vertex once. Multiplicities are enforced by the permutation. -/
theorem cancel {w v : Nat → Nat} {children : Nat → List Nat} {P roots : List Nat}
    (cover : P.Perm (roots ++ P.flatMap children))
    (row : ∀ p ∈ P, p+1 = 2^(w p)*41^(v p)*(children p).prod) :
    roots.prod * num P = 2^(weight w P) * 41^(weight v P) * P.prod := by
  rw [successor_product P row, perm_prod cover, List.prod_append]
  simp only [Nat.mul_assoc, Nat.mul_comm]

/-- The exceptional factors make both Euler inequalities strict. All products are
integers and the proof uses division-free inequalities. -/
theorem full_intervals {a e BS BT D VT : Nat} {S T : List Nat}
    (binary : (2^a+1)*num S=2^BS*41^D*S.prod)
    (repeated : (41^e+1)*num T=2^(BT+1)*41^VT*T.prod)
    (sumB : a=BS+BT) (sumE : e=D+VT) :
    41^D*num T < 2^(BT+1)*T.prod ∧ 2^(BT+1)*num S < 2*41^D*S.prod := by
  constructor
  · have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (41^e)) (num_pos T)
    rw [repeated, sumE, Nat.pow_add] at lt
    apply Nat.lt_of_mul_lt_mul_left (a := 41^VT)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using lt
  · have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2^a)) (num_pos S)
    rw [binary, sumB, Nat.pow_add] at lt
    have smaller : 2^BT * num S < 41^D * S.prod :=
      Nat.lt_of_mul_lt_mul_left (a := 2^BS) (by simpa [Nat.mul_assoc] using lt)
    have twice := Nat.mul_lt_mul_of_pos_left smaller (by decide : 0<2)
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using twice

/-- Project an exact pair of forest intervals to any specified known primes. -/
theorem known_intervals {d b : Nat} {S T KS KT RS RT : List Nat}
    (Sperm : S.Perm (KS++RS)) (Tperm : T.Perm (KT++RT))
    (positiveS : 0<S.prod) (positiveT : 0<T.prod)
    (full : 41^d*num T < 2^b*T.prod ∧ 2^b*num S < 2*41^d*S.prod) :
    41^d*num KT < 2^b*KT.prod ∧ 2^b*num KS < 2*41^d*KS.prod := by
  have pos {K R U : List Nat} (h : U.Perm (K++R)) (hp : 0<U.prod) : 0<K.prod := by
    rw [perm_prod h,List.prod_append] at hp
    exact Nat.pos_of_mul_pos_right hp
  have project {x y : Nat} {K R U : List Nat} (perm : U.Perm (K++R))
      (hp : 0<U.prod) (lt : x*num U < y*U.prod) : x*num K < y*K.prod := by
    have weak := Nat.mul_le_mul_left x (subratio perm)
    have strict := Nat.mul_lt_mul_of_pos_right lt (pos perm hp)
    apply Nat.lt_of_mul_lt_mul_right (a := U.prod)
    have combined := Nat.lt_of_le_of_lt weak (by simpa [Nat.mul_assoc] using strict)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using combined
  exact ⟨project Tperm positiveT full.1, project Sperm positiveS full.2⟩

end Repeated41ForestSplit
