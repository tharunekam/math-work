module

public import SumsetCircuits
public import PrefixTransplant
public import FormalConjectures.ErdosProblems.«41»

@[expose] public section
namespace Erdos41

theorem rectangleFree_of_triple {A : Set ℕ} (hA : NtupleCondition A 3) :
    SumsetCircuits.RectangleFree (fun z => z ∈ A) := by
  intro s t u v h₁ h₂ h₃ h₄
  let a := s+u
  let b := s+v
  let c := t+u
  let d := t+v
  have heq : a ::ₘ ({a,d} : Multiset ℕ) = a ::ₘ ({b,c} : Multiset ℕ) := by
    apply hA
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp
    · simp
    · simp [a,b,c,d]
      omega
  have hp := (Multiset.cons_inj_right _).mp heq
  have hm : a ∈ ({b,c} : Multiset ℕ) := hp ▸ (by simp : a ∈ ({a,d} : Multiset ℕ))
  simp [a,b,c] at hm
  omega

theorem circuit_bound_of_upstream {n : ℕ} (C : SumsetCircuits.Circuit n) (out : Fin n)
    (hA : NtupleCondition {z : ℕ | z ∈ C.val out} 3) :
    (C.val out).length ≤ C.joinGates.length + 1 :=
  SumsetCircuits.union_gate_bound C out (rectangleFree_of_triple hA)

theorem list_B3_iff_upstream (P : ℕ → Prop) :
    PrefixTransplant.B3 P ↔ NtupleCondition {n : ℕ | P n} 3 := by
  constructor
  · intro H I J hI hJ hi hj hs
    induction I using Quot.inductionOn with | _ u =>
      induction J using Quot.inductionOn with | _ v =>
        exact Multiset.coe_eq_coe.mpr (H u v hI hJ hi hj hs)
  · intro H u v hu hv hlu hlv he
    exact Multiset.coe_eq_coe.mp (H (u : Multiset ℕ) (v : Multiset ℕ) hu hv hlu hlv he)

#print axioms circuit_bound_of_upstream
#print axioms list_B3_iff_upstream
end Erdos41
