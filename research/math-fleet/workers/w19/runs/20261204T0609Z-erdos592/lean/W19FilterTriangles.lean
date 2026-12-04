/- SPDX-License-Identifier: Apache-2.0
Iterated neighborhood limits of a triangle-free graph cannot support
the three directions of a transitive triangle, even when filters repeat.
-/
import W19FilterShadows
namespace W19FilterTriangles
open Filter Set W19FilterShadows
universe u
variable {V : Type u}

def forward (g : SimpleGraph V) (F G : Filter V) : Prop :=
  ∀ᶠ x in F, ∀ᶠ y in G, g.Adj x y

theorem realize (g : SimpleGraph V) (F G H : Filter V) [F.NeBot] [G.NeBot] [H.NeBot]
    (fg : forward g F G) (fh : forward g F H) (gh : forward g G H) :
    ∃ x y z, g.Adj x y ∧ g.Adj x z ∧ g.Adj y z := by
  obtain ⟨x,hxg,hxh⟩ := (Filter.Eventually.and fg fh).exists
  obtain ⟨y,hxy,hyh⟩ := (Filter.Eventually.and hxg gh).exists
  obtain ⟨z,hxz,hyz⟩ := (Filter.Eventually.and hxh hyh).exists
  exact ⟨x,y,z,hxy,hxz,hyz⟩

theorem forbids (g : SimpleGraph V) (hg : g.CliqueFree 3) (F G H : Filter V)
    [F.NeBot] [G.NeBot] [H.NeBot] (fg : forward g F G) (fh : forward g F H) :
    ¬ forward g G H := by
  intro gh
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := realize g F G H fg fh gh
  exact g.isIndepSet_neighborSet_of_triangleFree hg x hxy hxz hyz.ne hyz

theorem diagonal (g : SimpleGraph V) (hg : g.CliqueFree 3) (F : Filter V) [F.NeBot] :
    ¬ forward g F F := fun h => forbids g hg F F F h h h

theorem independent_self_limit (g : SimpleGraph V) (hg : g.CliqueFree 3) (U : Ultrafilter V) :
    ∀ᶠ x in (U : Filter V), ∀ᶠ y in (U : Filter V), ¬g.Adj x y := by
  have h := diagonal g hg (U : Filter V)
  have mx : {x | ∀ᶠ y in (U : Filter V), g.Adj x y} ∉ U := h
  have evt : ∀ᶠ x in (U : Filter V), ¬∀ᶠ y in (U : Filter V), g.Adj x y :=
    U.compl_mem_iff_notMem.mpr mx
  filter_upwards [evt] with x hx
  exact U.compl_mem_iff_notMem.mpr hx
end W19FilterTriangles
