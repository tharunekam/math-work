import TerminalCounting
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib

/-! Translate the finite path calculation into Mathlib's perfect-matching theorem. -/
namespace Ramsey552.GraphTutte
open SimpleGraph Finset Ramsey552.FiniteRestore Ramsey552.CountInvariance

noncomputable def enumeration (A : Type) [Finite A] : Enumeration A := by
  classical
  letI := Fintype.ofFinite A
  exact ⟨(Finset.univ : Finset A).toList, Finset.nodup_toList _, fun a => by simp⟩

theorem walk_iff {A : Type} (G : SimpleGraph A) (x y : A) :
    RestoreComponent.Walk G.Adj x y ↔ G.Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih e
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ e ih => exact .tail ih e

private def componentCode {A : Type} (G : SimpleGraph A) : Coding A G.ConnectedComponent G.Adj where
  owner := G.connectedComponentMk
  correct := fun x y => (walk_iff G x y).trans SimpleGraph.ConnectedComponent.eq.symm

private theorem sumOn_finset {A : Type} (s : Finset A) (f : A → Nat) :
    sumOn s.toList f = ∑ x ∈ s, f x := by
  classical
  have fold (xs : List A) : sumOn xs f = (xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [sumOn,ih]
  rw [fold, ← List.sum_toFinset f (Finset.nodup_toList s), Finset.toList_toFinset]

/-- The intrinsic odd component count agrees with Mathlib on every finite simple graph,
including the empty graph and arbitrary duplicate-free complete vertex enumerations. -/
theorem odd_eq {A : Type} [Finite A] (G : SimpleGraph A) (xs : Enumeration A) :
    CanonicalCount.odd G.Adj (fun _ _ h => G.symm.symm _ _ h) xs = G.oddComponents.ncard := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite G.ConnectedComponent
  let L : Enumeration G.ConnectedComponent :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun c => by simp⟩
  have population (c : G.ConnectedComponent) :
      pop (componentCode G).owner c xs.elems = c.supp.ncard := by
    have h := TerminalCounting.fibreLength (componentCode G).owner c xs c.supp.toFinset.toList
      (Finset.nodup_toList _) (fun a => by
        change a ∈ c.supp.toFinset.toList ↔ G.connectedComponentMk a = c
        simpa only [Finset.mem_toList, Set.mem_toFinset] using c.mem_supp_iff a)
    simpa only [Finset.length_toList, Set.ncard_eq_toFinset_card'] using h
  have weight (c : G.ConnectedComponent) :
      pop (componentCode G).owner c xs.elems % 2 = if c ∈ G.oddComponents then 1 else 0 := by
    rw [population]
    change c.supp.ncard % 2 = if Odd c.supp.ncard then 1 else 0
    by_cases h : Odd c.supp.ncard
    · rw [if_pos h]
      exact Nat.odd_iff.mp h
    · rw [if_neg h]
      have hm : c.supp.ncard % 2 ≠ 1 := fun eq => h (Nat.odd_iff.mpr eq)
      omega
  rw [CanonicalCount.agrees _ xs xs (componentCode G) L, TerminalCounting.codedSum]
  change sumOn (Finset.univ : Finset G.ConnectedComponent).toList _ = _
  rw [sumOn_finset]
  calc
    _ = ∑ c : G.ConnectedComponent, (if c ∈ G.oddComponents then 1 else 0 : Nat) :=
      Finset.sum_congr rfl (fun c _ => weight c)
    _ = _ := by
      have sets : (Finset.univ.filter (fun c => c ∈ G.oddComponents)) = G.oddComponents.toFinset := by ext; simp
      simpa only [Finset.sum_boole, Nat.cast_id, sets, Set.ncard_eq_toFinset_card']

/-- Each verified deletion bound on surviving vertices is a Tutte condition.
The resulting perfect matching is an actual subgraph of the supplied graph. -/
theorem matching_of_bounds {A : Type} [Finite A] (G : SimpleGraph A)
    (bound : ∀ u : Set A,
      CanonicalCount.odd (fun x y : {a // a ∉ u} => G.Adj x.val y.val)
        (fun _ _ h => G.symm.symm _ _ h) (enumeration {a // a ∉ u}) ≤ u.ncard) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro u viol
  let H := (⊤ : G.Subgraph).deleteVerts u
  let X := {a // a ∉ u}
  let j (x : X) : H.verts := ⟨x.val, ⟨Set.mem_univ _,x.property⟩⟩
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun z : H.verts => z.val) h)
  have onto (y : H.verts) : ∃ x, j x = y := ⟨⟨y.val,y.property.2⟩,Subtype.ext rfl⟩
  have preserve (x y : X) : G.Adj x.val y.val ↔ H.coe.Adj (j x) (j y) := by
    change _ ↔ ((⊤ : G.Subgraph).deleteVerts u).Adj x.val y.val
    rw [Subgraph.deleteVerts_adj]
    simp [x.property,y.property]
  have eq := CountIsomorphism.oddIsomorphism
    (fun (x y : X) (h : G.Adj x.val y.val) => G.symm.symm _ _ h)
    (fun (x y : H.verts) (h : H.coe.Adj x y) => H.coe.symm.symm _ _ h)
    j (fun _ _ h => inj h) onto preserve (enumeration X) (enumeration H.verts)
  have enough : H.coe.oddComponents.ncard ≤ u.ncard := calc
    _ = CanonicalCount.odd H.coe.Adj (fun _ _ h => H.coe.symm.symm _ _ h) (enumeration H.verts) :=
      (odd_eq H.coe (enumeration H.verts)).symm
    _ = CanonicalCount.odd (fun x y : X => G.Adj x.val y.val) (fun _ _ h => G.symm.symm _ _ h) (enumeration X) :=
      eq.symm
    _ ≤ u.ncard := bound u
  change u.ncard < H.coe.oddComponents.ncard at viol
  exact Nat.not_lt_of_ge enough viol

end Ramsey552.GraphTutte

#print axioms Ramsey552.GraphTutte.odd_eq
#print axioms Ramsey552.GraphTutte.matching_of_bounds
