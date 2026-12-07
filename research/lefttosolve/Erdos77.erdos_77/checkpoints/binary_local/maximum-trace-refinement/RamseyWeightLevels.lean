import RamseyInverseProfile
import Mathlib.Data.Finset.Max

namespace Erdos77Inverse

open Finset SimpleGraph

noncomputable def upperLevel {V : Type*} [Fintype V] (w : V → ℝ) (v : V) : Finset V :=
  univ.filter (fun i => w v ≤ w i)

noncomputable def vertexOrder {V : Type*} [Fintype V] (w : V → ℝ) (v : V) : ℕ :=
  guaranteedOrder (upperLevel w v).card

theorem level_weight_cap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (M : ℝ) (h : HomogeneousWeightCap G w M) (v : V) :
    (vertexOrder w v : ℝ)*w v≤M := by
  classical
  apply weighted_level_bound G w M (w v) h (upperLevel w v)
  intro i hi
  exact (Finset.mem_filter.mp hi).2

/-- The number of vertices assigned integer level l is bounded by l^q.
Choosing the lowest weight in the fiber also covers repeated weights. -/
theorem level_fiber_bound {V : Type*} [Fintype V] (w : V → ℝ) (q : ℕ)
    (profile : ∀ j≤Fintype.card V,j≤(guaranteedOrder j)^q)
    (S : Finset V) (l : ℕ) :
    (S.filter (fun v => vertexOrder w v=l)).card≤l^q := by
  classical
  let F := S.filter (fun v => vertexOrder w v=l)
  change F.card≤l^q
  by_cases hF : F.Nonempty
  · obtain ⟨v,hv,least⟩ := F.exists_min_image w hF
    have cover : F⊆upperLevel w v := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,least i hi⟩
    have size := Finset.card_le_card cover
    have ambient : (upperLevel w v).card≤Fintype.card V := Finset.card_le_univ _
    have bound := profile _ ambient
    have lev : vertexOrder w v=l := (Finset.mem_filter.mp hv).2
    change (upperLevel w v).card≤(vertexOrder w v)^q at bound
    rw [lev] at bound
    exact size.trans bound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty]
    exact Nat.zero_le _

theorem second_level_at_least_two {V : Type*} [Fintype V] (w : V → ℝ)
    {u v : V} (ne : u≠v) (order : w v≤w u) : 2≤vertexOrder w v := by
  classical
  have subset : ({u,v} : Finset V)⊆upperLevel w v := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,order⟩
    · obtain rfl := Finset.mem_singleton.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_refl _⟩
  have h := Finset.card_le_card subset
  exact two_le_order _ (by simpa [ne] using h)

end Erdos77Inverse

#print axioms Erdos77Inverse.level_weight_cap
#print axioms Erdos77Inverse.level_fiber_bound
#print axioms Erdos77Inverse.second_level_at_least_two
