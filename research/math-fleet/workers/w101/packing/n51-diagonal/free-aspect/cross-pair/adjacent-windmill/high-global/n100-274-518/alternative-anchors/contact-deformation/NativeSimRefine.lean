module
public import W101Tables
@[expose] public section
namespace W101.CrossSquares
open OMA.S_mo_314229
structure RectPacking (A : Finset ℕ) (w h : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  rot : ℕ → Bool
  fit : ∀ k ∈ A, x k + wd k (rot k) ≤ w ∧ y k + ht k (rot k) ≤ h
  sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
    x k + wd k (rot k) ≤ x l ∨ x l + wd l (rot l) ≤ x k ∨
    y k + ht k (rot k) ≤ y l ∨ y l + ht l (rot l) ≤ y k
  area : ∑ k ∈ A, k * (k+1) = w*h


end W101.CrossSquares

namespace W101.CrossSquares
open OMA.S_mo_314229

/-- Refine every tile at once. Only the final child labels must have distinct
owners. Labels used in separate intermediate dissection trees may coincide. -/
def RectPacking.refineAll {A : Finset ℕ} {w h : ℕ} (p : RectPacking A w h)
    (parts : ℕ → Finset ℕ)
    (q : ∀ i, RectPacking (parts i) (wd i (p.rot i)) (ht i (p.rot i)))
    (owner : ℕ → ℕ)
    (home : ∀ i ∈ A, ∀ k ∈ parts i, owner k = i) :
    RectPacking (A.biUnion parts) w h := by
  let x := fun k => p.x (owner k) + (q (owner k)).x k
  let y := fun k => p.y (owner k) + (q (owner k)).y k
  let r := fun k => (q (owner k)).rot k
  have coordinates {i k : ℕ} (eq : owner k = i) :
      x k = p.x i + (q i).x k ∧ y k = p.y i + (q i).y k ∧ r k = (q i).rot k := by
    subst i
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨x, y, r, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi, hk⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨xk, yk, rk⟩ := coordinates (home i hi k hk)
    rw [xk, yk, rk]
    obtain ⟨hx, hy⟩ := p.fit i hi
    obtain ⟨cx, cy⟩ := (q i).fit k hk
    exact ⟨by omega, by omega⟩
  · intro k hk l hl ne
    obtain ⟨i, hi, hk⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨j, hj, hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨xk, yk, rk⟩ := coordinates (home i hi k hk)
    obtain ⟨xl, yl, rl⟩ := coordinates (home j hj l hl)
    rw [xk, yk, rk, xl, yl, rl]
    by_cases same : i = j
    · subst j
      rcases (q i).sep k hk l hl ne with e | e | e | e
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    · obtain ⟨kx, ky⟩ := (q i).fit k hk
      obtain ⟨lx, ly⟩ := (q j).fit l hl
      rcases p.sep i hi j hj same with e | e | e | e
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  · have dis : Set.PairwiseDisjoint (↑A : Set ℕ) parts := by
      intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro k hki hkj
      exact ne ((home i hi k hki).symm.trans (home j hj k hkj))
    rw [Finset.sum_biUnion dis]
    calc
      ∑ i ∈ A, ∑ k ∈ parts i, k * (k+1) = ∑ i ∈ A, i * (i+1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(q i).area]
        cases p.rot i <;> simp [wd, ht, Nat.mul_comm]
      _ = w*h := p.area

/-- Pairwise disjointness of the leaf inventories supplies the owner map. -/
noncomputable def RectPacking.refineDisjoint {A : Finset ℕ} {w h : ℕ} (p : RectPacking A w h)
    (parts : ℕ → Finset ℕ)
    (q : ∀ i, RectPacking (parts i) (wd i (p.rot i)) (ht i (p.rot i)))
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) parts) :
    RectPacking (A.biUnion parts) w h := by
  classical
  let owner (k : ℕ) := if h : k ∈ A.biUnion parts then Classical.choose (Finset.mem_biUnion.mp h) else 0
  apply p.refineAll parts q owner
  intro i hi k hk
  have mem : k ∈ A.biUnion parts := Finset.mem_biUnion.mpr ⟨i, hi, hk⟩
  let proof := Finset.mem_biUnion.mp mem
  obtain ⟨inside, child⟩ := Classical.choose_spec proof
  change (if h : k ∈ A.biUnion parts then Classical.choose (Finset.mem_biUnion.mp h) else 0) = i
  rw [dif_pos mem]
  by_contra different
  exact Finset.disjoint_left.mp (dis inside hi different) child hk

end W101.CrossSquares

#print axioms W101.CrossSquares.RectPacking.refineAll
#print axioms W101.CrossSquares.RectPacking.refineDisjoint
