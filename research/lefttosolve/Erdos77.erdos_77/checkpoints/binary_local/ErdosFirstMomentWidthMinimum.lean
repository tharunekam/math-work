import ErdosFirstMomentNativeWidth
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos77Modular

open Erdos77AdaptiveTwins (sumN)

private theorem sum_agree (n : ℕ) (f g : ℕ→ℕ) (eq : ∀i,i<n → f i=g i) :
    sumN n f=sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,sumN,ih (fun i hi => eq i (by omega)),eq n (by omega)]

private theorem fnSum_univ (n : ℕ) (f : Fin n→ℕ) : fnSum n f=∑i,f i := by
  induction n with
  | zero => simp [fnSum,sumN]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,←ih (fun i => f i.castSucc)]
    unfold fnSum
    rw [sumN]
    congr 1
    · apply sum_agree
      intro i hi
      simp [hi,Nat.lt_succ_of_lt hi]
    · simp [Fin.last]

private theorem tally {α : Type} (A : Finset α) (p : α→Bool) :
    (∑x∈A,if p x then (1:ℕ) else 0)=(A.filter (fun x => p x=true)).card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih => cases h:p x <;> simp [hx,h,ih]

/-- Taking each native vertex as a singleton child always gives an
actual presentation. Thus the minimum below exists for every graph,
independently of any Ramsey extremality hypothesis. -/
theorem present_singletons {n d : ℕ} (H : SimpleGraph (Fin n)) (width : n≤2^d) :
    Nonempty (GraphPresentation H d) := by
  classical
  let B : Fin n→Block := fun _ => singleton
  let C : Fin n→Fin n→Bool := fun i j => decide (H.Adj i j)
  have sym : ∀i j,C i j=C j i := fun i j => by
    change decide (H.Adj i j)=decide (H.Adj j i)
    rw [H.adj_comm i j]
  let G:=join n B C
  let label : G.V ≃ Fin n := {
    toFun := fun x => x.1
    invFun := fun i => ⟨i,()⟩
    left_inv := by rintro ⟨i,x⟩;cases x;rfl
    right_inv := fun _ => rfl }
  refine ⟨⟨G,WidthGraph.form n B C width sym (fun _ => WidthGraph.atom),label,?_,?_⟩⟩
  · intro s
    change fnSum n (fun i => if s ⟨i,()⟩ then 1 else 0) =
      (Finset.univ.filter (fun i : Fin n => s ⟨i,()⟩=true)).card
    rw [fnSum_univ]
    exact tally Finset.univ (fun i => s ⟨i,()⟩)
  · rintro ⟨i,u⟩ ⟨j,v⟩ ne
    cases u
    cases v
    have diff : i≠j := fun same => ne (by cases same;rfl)
    change joinEdge B C ⟨i,()⟩ ⟨j,()⟩=true ↔ H.Adj i j
    simp [joinEdge,diff,C]

private theorem self_width (n : ℕ) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => have positive : 0<2^n:=Nat.pow_pos (by decide);rw [Nat.pow_succ];omega

private theorem has_exponent {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∃d,Nonempty (GraphPresentation H d) := ⟨n,present_singletons H (self_width n)⟩

noncomputable def widthExponent {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact Nat.find (has_exponent H)

theorem widthExponent_attained {n : ℕ} (H : SimpleGraph (Fin n)) :
    Nonempty (GraphPresentation H (widthExponent H)) := by
  classical
  exact Nat.find_spec (has_exponent H)

theorem widthExponent_minimal {n d : ℕ} (H : SimpleGraph (Fin n)) (P : GraphPresentation H d) :
    widthExponent H≤d := by
  classical
  exact Nat.find_min' (has_exponent H) ⟨P⟩

/-- An actual Ramsey-critical graph, with its always-defined minimum
modular-arity exponent, obeys the explicit lower bound. -/
theorem exists_native_minimum_width_barrier (k t m : ℕ) (positive : 0<t)
    (scale : 2*t+2≤k) (ceiling : k-1≤2^m) :
    ∃H : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)),
      H.CliqueFree k ∧ Hᶜ.CliqueFree k ∧ t≤(m+m)*widthExponent H := by
  obtain ⟨H,r,b,allWidths⟩:=exists_native_critical_width_barrier k t m positive scale ceiling
  obtain ⟨P⟩:=widthExponent_attained H
  exact ⟨H,r,b,allWidths _ P⟩

end Erdos77Modular

#print axioms Erdos77Modular.present_singletons
#print axioms Erdos77Modular.widthExponent_attained
#print axioms Erdos77Modular.widthExponent_minimal
#print axioms Erdos77Modular.exists_native_minimum_width_barrier
