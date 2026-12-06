import RamseyCriticalDensity
import Support
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos77ExtensionRows

open Erdos77Binary (total)
open Erdos77CycleGap (bit)
open scoped BigOperators

/-- The native SimpleGraph induced by one color of an arbitrary finite
lower-triangular edge table. -/
def nativeGraph (n : ℕ) (g : Table) (c : Bool) : SimpleGraph (Fin n) where
  Adj i j := i≠j ∧ g (max i.val j.val) (min i.val j.val)=c
  symm := ⟨by intro i j h; exact ⟨h.1.symm,by simpa only [max_comm j.val i.val,min_comm j.val i.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem native_compl (n : ℕ) (g : Table) : (nativeGraph n g true)ᶜ=nativeGraph n g false := by
  ext i j
  change (i≠j ∧ ¬ (i≠j ∧ g (max i.val j.val) (min i.val j.val)=true)) ↔
    i≠j ∧ g (max i.val j.val) (min i.val j.val)=false
  by_cases same : i=j <;> cases e : g (max i.val j.val) (min i.val j.val) <;> simp [same]

private def setMask {n : ℕ} (s : Finset (Fin n)) (i : ℕ) : Bool :=
  if hi : i<n then decide (⟨i,hi⟩ ∈ s) else false

theorem size_sum (n : ℕ) (s : Mask) : size n s=∑ i : Fin n, if s i then 1 else 0 := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (fun x => x+(if s n then 1 else 0)) ih

private theorem setMask_size {n : ℕ} (s : Finset (Fin n)) : size n (setMask s)=s.card := by
  rw [size_sum]
  have val (i : Fin n) : (if setMask s i then 1 else 0 : ℕ)=(if i∈s then 1 else 0) := by
    simp [setMask,i.isLt]
  rw [Finset.sum_congr rfl (fun i _ => val i), Finset.sum_boole]
  have filter : (Finset.univ.filter (fun i : Fin n => i∈s))=s := Finset.ext (fun _ => by simp)
  exact congrArg Finset.card filter

private theorem row_has_of_clique {n k : ℕ} {g : Table} {c : Bool} {s : Finset (Fin n)}
    (h : (nativeGraph n g c).IsNClique k s) : Has n g c k := by
  refine ⟨setMask s,(setMask_size s).trans h.card_eq,?_⟩
  intro i hi j hj mi mj
  let u : Fin n:=⟨i,hi⟩
  let v : Fin n:=⟨j,by omega⟩
  have ui : u∈s := by simpa [setMask,hi,u] using mi
  have vi : v∈s := by simpa [setMask,show j<n by omega,v] using mj
  have ne : u≠v := fun e => (Nat.ne_of_gt hj) (congrArg Fin.val e)
  have adj:=(h.isClique ui vi ne).2
  change g (max i j) (min i j)=c at adj
  simpa only [max_eq_left (Nat.le_of_lt hj),min_eq_right (Nat.le_of_lt hj)] using adj

/-- The coordinate Ramsey hypothesis follows from the exact pinned
classicalRamsey on every cardinality at least that threshold. -/
theorem threshold_of_classicalRamsey {n k l : ℕ}
    (le : SimpleGraph.classicalRamsey k l≤n) (g : Table) :
    Has n g true k ∨ Has n g false l := by
  have card : SimpleGraph.classicalRamsey k l≤Fintype.card (Fin n) := by simpa using le
  rcases Erdos77Bounds.classicalRamsey_property_of_card k l card (nativeGraph n g true) with h|h
  · left
    have hc:=SimpleGraph.isNClique_map_copy_top h.some
    rw [Fintype.card_fin] at hc
    exact row_has_of_clique hc
  · right
    rw [native_compl] at h
    have hc:=SimpleGraph.isNClique_map_copy_top h.some
    rw [Fintype.card_fin] at hc
    exact row_has_of_clique hc

/-- The admissible-neighborhood density bound at the original Mathlib /
FormalConjectures classical Ramsey number. The binary word encoding is
certified both ways by entries_ofRow and ofRow_entries. -/
theorem actual_ramsey_density (n r b : ℕ) (g : Table) (positive : 0<r+b) (range : r+b≤n+1)
    (le : SimpleGraph.classicalRamsey (r+2) (b+2)≤n+2) :
    ((n+n:ℕ):ℤ)*total n (fun x => bit (admissible n r b g x)) ≤
      ((n:ℤ)+1-((r+b:ℕ):ℤ))*(2:ℤ)^n :=
  critical_density n r b g positive range (threshold_of_classicalRamsey le)

end Erdos77ExtensionRows

#print axioms Erdos77ExtensionRows.native_compl
#print axioms Erdos77ExtensionRows.threshold_of_classicalRamsey
#print axioms Erdos77ExtensionRows.actual_ramsey_density
