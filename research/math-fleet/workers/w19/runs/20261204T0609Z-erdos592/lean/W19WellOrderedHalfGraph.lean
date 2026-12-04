/- SPDX-License-Identifier: Apache-2.0 -/
import W19MonotoneHalfGraph

namespace W19WellOrderedHalfGraph
open W19StableUltrafilter W19InducedHalfGraph Set Filter
universe u
variable {V : Type u}

/-- Principal ultrafilters commute with every opposite parameter. -/
theorem pure_commutes (G : SimpleGraph V) (v : V) (D : Ultrafilter V) :
    Lift G (pure v) D ↔ Lift G D (pure v) := by
  change G.neighborSet v∈D ↔ {x | G.Adj x v}∈D
  rw [show G.neighborSet v={x | G.Adj x v} from Set.ext (fun _=>G.adj_comm _ _)]

/-- Every free ultrafilter on a well-order is cofinal in its own cut. -/
theorem good_mem [LinearOrder V] [WellFoundedLT V] (F : Ultrafilter V) (free : ∀ x,F≠pure x) :
    {x : V | Ioi x∈F}∈F := by
  classical
  by_contra bad
  let B := {x : V | Ioi x∉F}
  have large : B∈F := Ultrafilter.compl_mem_iff_notMem.mpr bad
  have ne : B.Nonempty := Filter.nonempty_of_mem (f:=(F : Filter V)) large
  obtain ⟨m,hm,minimal⟩ := wellFounded_lt.has_min B ne
  have upper : (Ioi m)ᶜ∈F := Ultrafilter.compl_mem_iff_notMem.mpr hm
  have singleton : ({m} : Set V)∈F := by
    apply Filter.mem_of_superset (Filter.inter_mem (f:=(F : Filter V)) large upper)
    rintro v ⟨hv,le⟩
    exact le_antisymm (le_of_not_gt le) (le_of_not_gt (minimal v hv))
  obtain ⟨w,_,pw⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton m) singleton
  exact free w pw

/-- For well-ordered hosts, asymmetry supplies the strict tails. The inputs only specify
independent large locations and independent large per-index requirements. -/
theorem on_regions [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph V) (free : G.CliqueFree 3)
    (F D : Ultrafilter V) (yes : Lift G F D) (no : ¬Lift G D F)
    (A B : Set V) (hA : A∈F) (hB : B∈D)
    (sL sR : ℕ→Set V) (hL : ∀ n,sL n∈F) (hR : ∀ n,sR n∈D) :
    ∃ e : ladder ↪g G,StrictMono (fun i=>e (.inl i)) ∧ StrictMono (fun i=>e (.inr i)) ∧
      ∀ n,e (.inl n)∈A ∧ e (.inr n)∈B ∧ e (.inl n)∈sL n ∧ e (.inr n)∈sR n := by
  have fFree : ∀ v,F≠pure v := by
    rintro v rfl
    exact no ((pure_commutes G v D).mp yes)
  have dFree : ∀ v,D≠pure v := by
    rintro v rfl
    exact no ((pure_commutes G v F).mpr yes)
  let A' := A ∩ {x : V | Ioi x∈F}
  let B' := B ∩ {x : V | Ioi x∈D}
  have la : A'∈F := Filter.inter_mem (f:=(F : Filter V)) hA (good_mem F fFree)
  have lb : B'∈D := Filter.inter_mem (f:=(D : Filter V)) hB (good_mem D dFree)
  obtain ⟨e,el,er,stay⟩ := W19MonotoneHalfGraph.within G free F D yes no A' B' la lb
    (fun _ hx=>hx.2) (fun _ hx=>hx.2) sL sR hL hR
  exact ⟨e,el,er,fun n=>⟨(stay n).1.1,(stay n).2.1.1,(stay n).2.2⟩⟩

end W19WellOrderedHalfGraph
