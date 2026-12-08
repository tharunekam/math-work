import TwelveNineAtlas
import TwelveEightAndSparseNine

namespace Erdos132.TwelvePhysical
open Erdos132.FieldTables (model_5521_0 model_5524_0)
open Erdos132.FieldTables.CatalogueWord (word)
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem root_5521 : RootExcluded 9 (word 9 (5521:Id)) := by
  have eq : word 9 (5521:Id)=Erdos132.ElevenSpectrum.Root5521.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5521 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveNineAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5521_0) ctx
    (by decide) (by decide) model_5521_0 chart (by decide +kernel)

theorem root_5524 : RootExcluded 9 (word 9 (5524:Id)) := by
  have eq : word 9 (5524:Id)=Erdos132.ElevenSpectrum.Root5524.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5524 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveNineAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5524_0) ctx
    (by decide) (by decide) model_5524_0 chart (by decide +kernel)

theorem all_nine (j : Id) (lower : 5521≤j.val) (upper : j.val≤5524) :
    RootExcluded 9 (word 9 j) := by
  have cases : j=(5521:Id) ∨ j=(5522:Id) ∨ j=(5523:Id) ∨ j=(5524:Id) := by
    have : j.val=5521 ∨ j.val=5522 ∨ j.val=5523 ∨ j.val=5524 := by omega
    rcases this with h|h|h|h <;> simp_all [Fin.ext_iff]
  rcases cases with rfl|rfl|rfl|rfl
  · exact root_5521
  · exact root_5522
  · exact root_5523
  · exact root_5524

end Erdos132.TwelvePhysical
#print axioms Erdos132.TwelvePhysical.all_nine
