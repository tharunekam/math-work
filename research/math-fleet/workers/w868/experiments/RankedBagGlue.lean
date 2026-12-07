import FormalConjectures.ErdosProblems.«595»
import Mathlib.Data.Nat.Pairing

namespace W868.RankedBagGlue

open SimpleGraph

/-- A layer is restricted to edges of the host; its two indices are a home
rank and a triangle-free layer for that home. -/
def layer {V B : Type*} (G : SimpleGraph V) (home : Sym2 V → B)
    (rank : B → ℕ) (H : B → ℕ → SimpleGraph V) (n : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ rank (home s(x,y)) = (Nat.unpair n).1 ∧
    (H (home s(x,y)) (Nat.unpair n).2).Adj x y
  symm := ⟨by
    intro x y e
    have swap : s(y,x) = s(x,y) := Sym2.eq_swap
    exact ⟨e.1.symm, by simpa only [swap] using e.2.1,
      by simpa only [swap] using e.2.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

/-- Gluing countably coverable edge homes indexed by a special order tree.
The homes of each triangle need a common upper bound, and comparable homes
of equal rank must be equal. The bags need not have finite adhesion. -/
theorem cover_of_ranked_homes {V B : Type*} [PartialOrder B]
    (G : SimpleGraph V) (home : Sym2 V → B) (rank : B → ℕ)
    (H : B → ℕ → SimpleGraph V)
    (chain : ∀ {a b d : B}, a ≤ d → b ≤ d → a ≤ b ∨ b ≤ a)
    (separates : ∀ {a b : B}, a ≤ b → rank a = rank b → a = b)
    (triangle : ∀ {x y z : V}, G.Adj x y → G.Adj x z → G.Adj y z →
      ∃ d : B, home s(x,y) ≤ d ∧ home s(x,z) ≤ d ∧ home s(y,z) ≤ d)
    (free : ∀ b n, (H b n).CliqueFree 3)
    (covered : ∀ {x y : V}, G.Adj x y → ∃ n, (H (home s(x,y)) n).Adj x y) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  refine ⟨layer G home rank H, ?_, ?_⟩
  · intro n s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨exy, rxy, hxy⟩ := xy
    obtain ⟨exz, rxz, hxz⟩ := xz
    obtain ⟨eyz, ryz, hyz⟩ := yz
    obtain ⟨d, da, db, dc⟩ := triangle exy exz eyz
    have same {a b : B} (ha : a ≤ d) (hb : b ≤ d)
        (hr : rank a = rank b) : a = b := by
      rcases chain ha hb with h | h
      · exact separates h hr
      · exact (separates h hr.symm).symm
    have ab := same da db (rxy.trans rxz.symm)
    have ac := same da dc (rxy.trans ryz.symm)
    have e₂ : (H (home s(x,y)) (Nat.unpair n).2).Adj x z := by
      rw [ab]
      exact hxz
    have e₃ : (H (home s(x,y)) (Nat.unpair n).2).Adj y z := by
      rw [ac]
      exact hyz
    exact free _ _ {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,e₂,e₃⟩)
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro e
      obtain ⟨i, hi⟩ := covered e
      refine ⟨Nat.pair (rank (home s(x,y))) i, ?_⟩
      change G.Adj x y ∧ rank (home s(x,y)) =
        (Nat.unpair (Nat.pair (rank (home s(x,y))) i)).1 ∧
        (H (home s(x,y)) (Nat.unpair (Nat.pair (rank (home s(x,y))) i)).2).Adj x y
      rw [Nat.unpair_pair]
      exact ⟨e,rfl,hi⟩
    · rintro ⟨_, e⟩
      exact e.1

end W868.RankedBagGlue

#print axioms W868.RankedBagGlue.cover_of_ranked_homes
