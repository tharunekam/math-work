module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
public import Init.Omega
public import Init.Data.Nat.Dvd

@[expose] public section
namespace A154258.PrimeMatching

def PrimeFactorProperty (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ a b, n=a*b → a=1 ∨ b=1

def Excludes (n a b : Nat) : Prop := ∀ d, a ≤ d → d < b → n % d ≠ 0

theorem checked_range (n a len : Nat)
    (checked : (List.range len).all (fun j => decide (n%(a+j)≠0)) = true) :
    Excludes n a (a+len) := by
  intro d hlo hhi
  have eqn : a+(d-a) = d := by omega
  have t := List.all_eq_true.mp checked (d-a) (List.mem_range.mpr (by omega))
  rw [eqn] at t
  exact of_decide_eq_true t

theorem exclude_join {n a b c : Nat} (h : Excludes n a b) (k : Excludes n b c) :
    Excludes n a c := by
  intro d hlo hhi
  exact if s : d<b then h d hlo s else k d (by omega) hhi

theorem prime_of_trial {n k : Nat} (size : 2≤n) (cut : n < (k+1)*(k+1))
    (checked : Excludes n 2 (k+1)) : PrimeFactorProperty n := by
  refine ⟨size, ?_⟩
  intro a b eqn
  exact if h1 : a=1 then Or.inl h1 else if h2 : b=1 then Or.inr h2 else by
    have a0 : a≠0 := by intro h; rw [h, Nat.zero_mul] at eqn; omega
    have b0 : b≠0 := by intro h; rw [h, Nat.mul_zero] at eqn; omega
    have nd : ∀ d, 2≤d → d≤k → d∣n → False := by
      intro d hl hr dv
      exact (checked d hl (by omega)) (Nat.mod_eq_zero_of_dvd dv)
    have dvA : a∣n := ⟨b, eqn⟩
    have dvB : b∣n := ⟨a, by rw [eqn, Nat.mul_comm]⟩
    exact if a_le : a≤k then False.elim (nd a (by omega) a_le dvA)
    else if b_le : b≤k then False.elim (nd b (by omega) b_le dvB)
    else by
      have lower := Nat.mul_le_mul (show k+1≤a by omega) (show k+1≤b by omega)
      omega

def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | k+1 => let z := fibPair k; (z.2,z.1+z.2)
def F (k : Nat) := (fibPair k).1

structure Representation where
  prime : Nat
  ordinary : Nat
  squared : Nat

def Arithmetic (n : Nat) (w : Representation) : Prop :=
  2<w.prime ∧ w.prime%2=1 ∧ 1<w.ordinary ∧ 1<w.squared ∧
  (F w.ordinary%2=1 ∨ F w.squared%2=1) ∧ w.prime+F w.ordinary+F w.squared*F w.squared=n

def arithmeticTest (n : Nat) (w : Representation) : Bool :=
  decide (2<w.prime ∧ w.prime%2=1 ∧ 1<w.ordinary ∧ 1<w.squared ∧
  (F w.ordinary%2=1 ∨ F w.squared%2=1) ∧ w.prime+F w.ordinary+F w.squared*F w.squared=n)

def Disjoint (u v : Representation) : Prop :=
  u.prime≠v.prime ∧ u.ordinary≠v.ordinary ∧ u.squared≠v.squared

instance (u v : Representation) : Decidable (Disjoint u v) := inferInstanceAs
  (Decidable (u.prime≠v.prime ∧ u.ordinary≠v.ordinary ∧ u.squared≠v.squared))

#print axioms prime_of_trial
end A154258.PrimeMatching
