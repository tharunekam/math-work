import CoreTwentyNineSupport
import SixCatalogueSupport
import SixObserverCatalogue
import PhysicalCatalogueTransport

namespace Erdos132.CoreTwentyNineCatalogueSupport

open Erdos132.PatternRestriction Erdos132.FiveSpokeEncoding
open Erdos132.SixCatalogueSupport
open Erdos132.CoreTwentyNineObserverEntries

def frame (omitted : Fin 6) (edge : Fin 10) : Fin 7 :=
  label core (Erdos132.CoreTwentyNineSupport.positions omitted (edgeLeft edge))
    (Erdos132.CoreTwentyNineSupport.positions omitted (edgeRight edge))

def localPattern (omitted : Fin 6) (actual : Fin 6 → Fin 7) (i j : Fin 6) : Fin 7 :=
  if first : i.val < 5 then
    if second : j.val < 5 then
      core (Erdos132.CoreTwentyNineSupport.positions omitted ⟨i.val, first⟩)
        (Erdos132.CoreTwentyNineSupport.positions omitted ⟨j.val, second⟩)
    else actual (Erdos132.CoreTwentyNineSupport.positions omitted ⟨i.val, first⟩)
  else if second : j.val < 5 then
    actual (Erdos132.CoreTwentyNineSupport.positions omitted ⟨j.val, second⟩)
  else 0

def localSite (omitted : Fin 6) (i : Fin 6) : Fin 7 :=
  if old : i.val < 5 then
    (Erdos132.CoreTwentyNineSupport.positions omitted ⟨i.val, old⟩).castSucc
  else 6

private theorem localSite_injective : ∀ omitted, Function.Injective (localSite omitted) := by
  decide +kernel

private theorem local_edges (actual : Fin 6 → Fin 7) :
    ∀ omitted i j, i ≠ j →
      label (joined actual) (localSite omitted i) (localSite omitted j) =
        label (localPattern omitted actual) i j := by
  intro omitted i j distinct
  fin_cases omitted <;> fin_cases i <;> fin_cases j <;>
    simp_all [label, localPattern, localSite, joined, core, Erdos132.CoreTwentyNineSupport.positions]

def localEmbedding (omitted : Fin 6) (actual : Fin 6 → Fin 7) :
    Embedding (localPattern omitted actual) (joined actual) where
  site := ⟨localSite omitted, localSite_injective omitted⟩
  colour := Function.Embedding.refl _
  edges := local_edges actual omitted

theorem local_contains (A : Finset Erdos132.PlanarGram.Plane) (omitted : Fin 6)
    (actual : Fin 6 → Fin 7)
    (contained : Erdos132.PhysicalCatalogueTransport.Contains A (joined actual)) :
    Erdos132.PhysicalCatalogueTransport.Contains A (localPattern omitted actual) :=
  Erdos132.PhysicalCatalogueTransport.restrict (localEmbedding omitted actual) contained

theorem old_edges (omitted : Fin 6) (actual : Fin 6 → Fin 7) :
    ∀ edge, label (localPattern omitted actual)
      (edgeLeft edge).castSucc (edgeRight edge).castSucc = frame omitted edge := by
  intro edge
  fin_cases omitted <;> fin_cases edge <;> rfl

theorem observer_edges (omitted : Fin 6) (actual : Fin 6 → Fin 7) :
    (fun i : Fin 5 => label (localPattern omitted actual) i.castSucc 5) =
      (fun i => actual (Erdos132.CoreTwentyNineSupport.positions omitted i)) := by
  funext i
  fin_cases i <;> rfl

private theorem all_seven_checked : ∀ omitted,
    FullCheck (frame omitted) (Erdos132.CoreTwentyNineSupport.mask omitted) := by
  decide +kernel

theorem full_admitted (omitted : Fin 6) (row : Row) (full : UsesAll (frame omitted) row) :
    (Erdos132.CoreTwentyNineSupport.mask omitted).testBit (encode row).val = true :=
  full_admits (frame omitted) (Erdos132.CoreTwentyNineSupport.mask omitted) (all_seven_checked omitted) row full

end Erdos132.CoreTwentyNineCatalogueSupport

#print axioms Erdos132.CoreTwentyNineCatalogueSupport.localEmbedding
#print axioms Erdos132.CoreTwentyNineCatalogueSupport.local_contains
#print axioms Erdos132.CoreTwentyNineCatalogueSupport.old_edges
#print axioms Erdos132.CoreTwentyNineCatalogueSupport.observer_edges
#print axioms Erdos132.CoreTwentyNineCatalogueSupport.full_admitted
