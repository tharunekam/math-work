/- SPDX-License-Identifier: Apache-2.0 -/
import Init

/-! Each row has countably many points. Match point x in row i to point x
in row i+1. The only directed edges below go from an earlier row to a later
row. Ignoring orientations gives countably many disjoint one-way paths.
Any countably infinite row order can be assigned on these labels. -/
namespace W97SuccessorMatching

def E (i j x y : Nat) : Prop := i + 1 = j ∧ x = y

theorem triangle_free (i j k x y z : Nat) (hjk : j < k)
    (hxy : E i j x y) (hxz : E i k x z) : False := by
  have a := hxy.1
  have b := hxz.1
  omega

/-- On each original row, every forward-neighborhood equivalence class
contains only one point, even after restricting the source row.
Finite profiles on a restricted source therefore force boundedly many
source labels when the later rows have been left in place. -/
theorem finite_profiles_bound (i m : Nat) (S : Nat → Prop) (code : Nat → Fin m)
    (same : ∀ x x', S x → S x' → code x = code x' →
      ∀ j, i < j → ∀ y, E i j x y ↔ E i j x' y) :
    ∃ N, ∀ x, S x → x ≤ N := by
  classical
  have inj (x x' : Nat) (hx : S x) (hx' : S x') (he : code x = code x') : x' = x :=
    ((same x x' hx hx' he (i+1) (Nat.lt_succ_self _) x).mp ⟨rfl,rfl⟩).2
  let pre (c : Fin m) := ∃ x, S x ∧ code x = c
  let repr (c : Fin m) := if h : pre c then Classical.choose h else 0
  let L := 0 :: List.ofFn repr
  refine ⟨L.max (by simp [L]),fun x hx => ?_⟩
  have used : pre (code x) := ⟨x,hx,rfl⟩
  have hs : S (repr (code x)) ∧ code (repr (code x)) = code x := by
    simpa only [repr,dif_pos used] using Classical.choose_spec used
  have eq := inj x _ hx hs.1 hs.2.symm
  have mem : x ∈ List.ofFn repr := List.mem_ofFn.mpr ⟨code x,eq⟩
  exact List.le_max_of_mem (l := L) (List.mem_cons_of_mem _ mem)

/-- Passing to even-numbered rows removes every edge. Thus this obstruction
only rules out finite-profile regularity on the unchanged row system. -/
theorem even_rows_independent (i j x y : Nat) : ¬ E (2*i) (2*j) x y := by
  intro h
  have := h.1
  omega

end W97SuccessorMatching
