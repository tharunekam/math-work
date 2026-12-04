/- SPDX-License-Identifier: Apache-2.0
In a triangle-free ordered countergraph a filter-limit of neighborhoods is
independent. A single full suborder can therefore avoid finitely many such
limits even when each limit aggregates an infinite family of vertices.
-/
import W19NeighborhoodPruning
import Mathlib.Order.Filter.Ultrafilter.Basic
namespace W19FilterShadows
open Ordinal Set Filter W19NeighborhoodPruning
universe u v
variable {V : Type u} {I : Type v}

def shadow (g : SimpleGraph V) (p : I → V) (F : Filter I) : Set V :=
  {v | ∀ᶠ i in F, g.Adj (p i) v}

theorem independent (g : SimpleGraph V) (ht : g.CliqueFree 3) (p : I → V)
    (F : Filter I) [F.NeBot] : g.IsIndepSet (shadow g p F) := by
  intro x hx y hy hxy
  obtain ⟨i,hix,hiy⟩ := (Filter.Eventually.and hx hy).exists
  exact g.isIndepSet_neighborSet_of_triangleFree ht (p i) hix hiy hxy

theorem avoid_finite (g : SimpleGraph V) (p : I → V) (U : Ultrafilter I)
    (L : List V) (h : ∀ v∈L, v ∉ shadow g p U) :
    ∀ᶠ i in (U : Filter I), ∀ v∈L, ¬g.Adj (p i) v := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have nx : {i | g.Adj (p i) x} ∉ U := h x List.mem_cons_self
    have evt : ∀ᶠ i in (U : Filter I), ¬g.Adj (p i) x := U.compl_mem_iff_notMem.mpr nx
    filter_upwards [evt,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))] with i hi his
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun eq => eq ▸ hi) (his _)

variable [LinearOrder V] [WellFoundedLT V]

theorem full_avoid_shadow {a : Ordinal.{u}} (hV : typeLT V = ω^a) (g : SimpleGraph V)
    (ht : g.CliqueFree 3) (hn : ∀ T : Set V, g.IsIndepSet T → typeLT T ≠ ω^a)
    (S : Set V) (hS : typeLT S = ω^a) (p : I → V) (U : Ultrafilter I) :
    ∃ T ⊆ S, typeLT T=ω^a ∧ ∀ L : List V, (∀ v∈L,v∈T) →
      ∀ᶠ i in (U : Filter I), ∀ v∈L, ¬g.Adj (p i) v := by
  have small : typeLT (shadow g p U) < ω^a :=
    lt_of_le_of_ne ((type_set_le _).trans hV.le) (hn _ (independent g ht p U))
  refine ⟨S \ shadow g p U,fun _ hx => hx.1,delete_small hV S hS _ small,?_⟩
  intro L hL
  exact avoid_finite g p U L (fun v hv => (hL v hv).2)
end W19FilterShadows
