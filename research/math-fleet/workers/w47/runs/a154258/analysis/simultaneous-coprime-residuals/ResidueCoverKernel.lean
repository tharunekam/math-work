import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Basic

set_option autoImplicit false
namespace A154258.ResidueCertificate
open Nat

structure Condition where
  modulus : ℕ
  residue : ℕ
deriving DecidableEq, BEq, LawfulBEq, Inhabited

def holds (n : ℕ) (a : Condition) : Prop := n%a.modulus=a.residue

structure Node where
  assumptions : List Condition
  tuple : ℕ
  children : List ℕ
deriving Inhabited

def verifyNode (node : ℕ→Node) (conflicts : ℕ→List Condition) (i : ℕ) : Bool :=
  let v:=node i
  (conflicts v.tuple).all fun a =>
    (v.assumptions.any fun b => decide (b.modulus=a.modulus ∧ b.residue≠a.residue)) ||
    (v.children.any fun j =>
      decide (j<i) && (node j).assumptions.all fun b => decide (b=a) || v.assumptions.contains b)

private theorem splitOr {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

/-- A checked finite descending decision graph covers every natural-number input.
The hypotheses bind only finite congruence checks; no primality assumption occurs here. -/
theorem accepted_covers (node : ℕ→Node) (conflicts : ℕ→List Condition) (root : ℕ)
    (checked : ∀ i, i≤root → verifyNode node conflicts i = true)
    (initial : (node root).assumptions=[]) (n : ℕ) :
    ∃ k, ∀ a ∈ conflicts k, ¬holds n a := by
  classical
  have walk (i : ℕ) : i≤root → (∀ c ∈ (node i).assumptions, holds n c) →
      ∃ k, ∀ c ∈ conflicts k, ¬holds n c := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro bound assumptions
      by_cases good : ∀ c ∈ conflicts (node i).tuple, ¬holds n c
      · exact ⟨_,good⟩
      push Not at good
      obtain ⟨a,amem,ahit⟩ := good
      have checker := checked i bound
      unfold verifyNode at checker
      have valid := List.all_eq_true.mp checker a amem
      rcases splitOr valid with collision | other
      · obtain ⟨b,bmem,cond⟩ := List.any_eq_true.mp collision
        obtain ⟨same,diff⟩ := of_decide_eq_true cond
        have bhit := assumptions b bmem
        unfold holds at ahit bhit
        rw [same] at bhit
        exact False.elim (diff (bhit.symm.trans ahit))
      · obtain ⟨j,_,covers⟩ := List.any_eq_true.mp other
        obtain ⟨lt,subs⟩ := splitAnd covers
        have prev : j<i := of_decide_eq_true lt
        apply ih j prev (by omega)
        intro b bmem
        have matchB := List.all_eq_true.mp subs b bmem
        rcases splitOr matchB with same | old
        · rw [of_decide_eq_true same]
          exact ahit
        · exact assumptions b (by simpa only [List.contains_iff_mem] using old)
  apply walk root (Nat.le_refl _)
  intro c mem
  rw [initial] at mem
  exact False.elim (List.not_mem_nil mem)

/-- A common prime of two positive translated residuals is detected by a residue class
whose modulus divides the difference of their fixed shifts. -/
theorem factor_forces_condition {n a b p : ℕ} (aB : a≤b) (bN : b≤n)
    (pa : p ∣ n-a) (pb : p ∣ n-b) :
    p∣b-a ∧ holds n ⟨p,a%p⟩ := by
  constructor
  · have gap := Nat.dvd_sub pa pb
    rwa [show n-a-(n-b)=b-a by omega] at gap
  · change n%p=a%p
    calc
      n%p=(a+(n-a))%p := congrArg (fun x=>x%p) (by omega)
      _ = a%p := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd pa,Nat.add_zero,Nat.mod_mod]

theorem coprime_of_checked_factors {n a b : ℕ} (aB : a≤b) (bN : b≤n)
    (bad : List Condition)
    (complete : ∀ p, p.Prime → p∣b-a → holds n ⟨p,a%p⟩ → ∃ c∈bad, holds n c)
    (clear : ∀ c∈bad, ¬holds n c) : Coprime (n-a) (n-b) := by
  by_contra hit
  obtain ⟨p,hp,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hit
  obtain ⟨gap,eq⟩ := factor_forces_condition aB bN pa pb
  obtain ⟨c,mem,holdsC⟩ := complete p hp gap eq
  exact clear c mem holdsC

#print axioms accepted_covers
#print axioms factor_forces_condition
#print axioms coprime_of_checked_factors
end A154258.ResidueCertificate
