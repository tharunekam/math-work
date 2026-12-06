import FormalConjectures.ErdosProblems.«595»
import Mathlib.Tactic

namespace W868

open SimpleGraph

/-- A union of at most continuum many induced subgraphs with countable
triangle-free covers again has a countable triangle-free cover. The sets
may overlap and both the vertex type and index type are universe-polymorphic. -/
theorem cover_of_coverable_family {V I : Type*} (G : SimpleGraph V) (S : I → Set V)
    (code : I ↪ (ℕ → Bool)) (all : ∀ x, ∃ i, x ∈ S i)
    (covered : ∀ i, Erdos595.IsCountableUnionOfTriangleFree (G.induce (S i))) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  choose cell member using all
  choose H free cover using covered
  let inside (n : ℕ) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ ∃ (i : I) (_ : cell x = i) (_ : cell y = i)
      (hx : x ∈ S i) (hy : y ∈ S i), (H i n).Adj ⟨x, hx⟩ ⟨y, hy⟩
    symm := ⟨by
      rintro x y ⟨e, i, hx, hy, sx, sy, a⟩
      exact ⟨e.symm, i, hy, hx, sy, sx, a.symm⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  let cut (n : ℕ) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ code (cell x) n ≠ code (cell y) n
    symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  have inside_free (n : ℕ) : (inside n).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    rcases xy.2 with ⟨i, xi, yi, sx, sy, a⟩
    rcases xz.2 with ⟨j, xj, zj, _, sz, b⟩
    rcases yz.2 with ⟨k, yk, zk, _, _, c⟩
    have hij := xi.symm.trans xj
    have hik := yi.symm.trans yk
    cases hij
    cases hik
    exact free i n {⟨x, sx⟩, ⟨y, sy⟩, ⟨z, sz⟩}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨a, b, c⟩)
  have cut_free (n : ℕ) : (cut n).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    have two : ∀ p q r : Bool, p ≠ q → p ≠ r → q ≠ r → False := by decide
    exact two _ _ _ xy.2 xz.2 yz.2
  let layers (n : ℕ) := if n % 2 = 0 then inside (n / 2) else cut (n / 2)
  refine ⟨layers, ?_, ?_⟩
  · intro n
    dsimp only [layers]
    split <;> first | exact inside_free _ | exact cut_free _
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro e
      by_cases same : cell x = cell y
      · have hy : y ∈ S (cell x) := same ▸ member y
        have a : (G.induce (S (cell x))).Adj ⟨x, member x⟩ ⟨y, hy⟩ := e
        rw [cover (cell x), SimpleGraph.iSup_adj] at a
        obtain ⟨n, a⟩ := a
        refine ⟨2 * n, ?_⟩
        have fm : (2 * n) % 2 = 0 := by omega
        have fd : (2 * n) / 2 = n := by omega
        rw [show layers (2 * n) = inside n by simp [layers, fm, fd]]
        exact ⟨e, cell x, rfl, same.symm, member x, hy, a⟩
      · have sep : ∃ n, code (cell x) n ≠ code (cell y) n := by
          by_contra! eq
          exact same (code.injective (funext eq))
        obtain ⟨n, hn⟩ := sep
        refine ⟨2 * n + 1, ?_⟩
        have fd : (2 * n + 1) / 2 = n := by omega
        rw [show layers (2 * n + 1) = cut n by simp [layers, fd]]
        exact ⟨e, hn⟩
    · rintro ⟨n, hn⟩
      dsimp only [layers] at hn
      split at hn <;> exact hn.1

#print axioms W868.cover_of_coverable_family

end W868
