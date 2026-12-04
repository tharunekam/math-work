/- SPDX-License-Identifier: Apache-2.0 -/
import W19ProtectedFans

/-! Countable coherent iteration of protected finite extensions. Row n has
one new original vertex and one new midpoint for each of the n old vertices. -/
namespace W19SubdivisionRows
open W19OmegaRows W19ProtectedFans
noncomputable section

structure Row {g : SimpleGraph Carrier} (q : Base g) (n : ℕ) where
  branch : q.centers
  mid : Fin n → Carrier

variable {g : SimpleGraph Carrier} {q : Base g}
abbrev Past (q : Base g) (n : ℕ) := ∀ j : ℕ, j < n → Row q j

private def oldBranch {n : ℕ} (old : Past q n) (i : Fin n) := (old i.val i.isLt).branch

def seen {n : ℕ} (old : Past q n) : Finset Carrier := by
  classical
  exact Finset.univ.biUnion (fun i : Fin n =>
    insert (old i.val i.isLt).branch.val (Finset.univ.image (old i.val i.isLt).mid))

theorem branch_seen {n : ℕ} (old : Past q n) (i : Fin n) :
    (old i.val i.isLt).branch.val ∈ seen old := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_insert_self _ _⟩

theorem mid_seen {n : ℕ} (old : Past q n) (i : Fin n) (j : Fin i.val) :
    (old i.val i.isLt).mid j ∈ seen old := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

structure Extends {n : ℕ} (old : Past q n) (r : Row q n) : Prop where
  fresh : ∀ p ∈ seen old, p < r.branch.val ∧ ¬g.Adj p r.branch.val
  inserted : ∀ i, r.mid i ∈ q.space ∧ r.mid i ∉ seen old ∧
    g.Adj (old i.val i.isLt).branch.val (r.mid i) ∧ g.Adj (r.mid i) r.branch.val ∧
    ∀ p ∈ seen old, p ≠ (old i.val i.isLt).branch.val → ¬g.Adj p (r.mid i)
  split : ∀ i j, r.mid i = r.mid j → (old i.val i.isLt).branch = (old j.val j.isLt).branch
  separate : ∀ i j, ¬g.Adj (r.mid i) (r.mid j)

theorem next (tri : g.CliqueFree 3) (finite : FiniteCodegrees g) {n : ℕ} (old : Past q n) :
    ∃ r : Row q n, Extends old r := by
  classical
  let J := Finset.univ.image (oldBranch old)
  have recorded : ∀ j∈J, (j : Carrier) ∈ seen old := by
    rintro _ hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact branch_seen old i
  let position (i : Fin n) : J := ⟨oldBranch old i,Finset.mem_image_of_mem _
    (Finset.mem_univ i)⟩
  obtain ⟨y,hy,fresh,m,inserted,separate⟩ := extend g tri finite q (seen old) J recorded
  let row : Row q n := ⟨⟨y,hy⟩,fun i => m (position i)⟩
  refine ⟨row,⟨fresh,fun i => inserted (position i),?_,fun i j => separate _ _⟩⟩
  intro i j eq
  exact congrArg (fun p : J => p.val) (m.injective eq)

structure Sequence (q : Base g) where
  row : (n : ℕ) → Row q n
  valid : ∀ n, Extends (fun i (_ : i<n) => row i) (row n)

theorem construct (tri : g.CliqueFree 3) (finite : FiniteCodegrees g) (q : Base g) :
    Nonempty (Sequence q) := by
  classical
  have chooseNext (n : ℕ) := fun old : Past q n => next tri finite old
  choose pick works using chooseNext
  let r : (n : ℕ) → Row q n := Nat.lt_wfRel.wf.fix pick
  refine ⟨⟨r,fun n => ?_⟩⟩
  have eq : r n = pick n (fun i _ => r i) := WellFounded.fix_eq _ _ n
  rw [eq]
  exact works n (fun i _ => r i)
end
end W19SubdivisionRows
