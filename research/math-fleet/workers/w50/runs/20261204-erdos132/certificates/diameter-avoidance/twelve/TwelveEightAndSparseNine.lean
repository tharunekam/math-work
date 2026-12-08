import TwelveEightAtlas
import FieldPhysicalPage17
import FieldPhysicalPage18
import FieldPhysicalPage19

namespace Erdos132.TwelvePhysical
open Erdos132.FieldTables (model_5507_0 model_5508_0 model_5509_0 model_5510_0 model_5511_0
  model_5512_0 model_5513_0 model_5514_0 model_5515_0 model_5516_0 model_5517_0
  model_5518_0 model_5519_0 model_5520_0 model_5522_0 model_5523_0)
open Erdos132.FieldTables.CatalogueWord (word)
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem root_5507 : RootExcluded 8 (word 8 (5507:Id)) := by
  have eq : word 8 (5507:Id)=Erdos132.ElevenSpectrum.Root5507.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5507 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5507_0) ctx
    (by decide) (by decide) model_5507_0 chart (by decide +kernel)

theorem root_5508 : RootExcluded 8 (word 8 (5508:Id)) := by
  have eq : word 8 (5508:Id)=Erdos132.ElevenSpectrum.Root5508.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5508 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5508_0) ctx
    (by decide) (by decide) model_5508_0 chart (by decide +kernel)

theorem root_5509 : RootExcluded 8 (word 8 (5509:Id)) := by
  have eq : word 8 (5509:Id)=Erdos132.ElevenSpectrum.Root5509.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5509 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5509_0) ctx
    (by decide) (by decide) model_5509_0 chart (by decide +kernel)

theorem root_5510 : RootExcluded 8 (word 8 (5510:Id)) := by
  have eq : word 8 (5510:Id)=Erdos132.ElevenSpectrum.Root5510.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5510 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5510_0) ctx model_5510_0
    (by decide) (by decide) chart (by decide +kernel)

theorem root_5511 : RootExcluded 8 (word 8 (5511:Id)) := by
  have eq : word 8 (5511:Id)=Erdos132.ElevenSpectrum.Root5511.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5511 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5511_0) ctx model_5511_0
    (by decide) (by decide) chart (by decide +kernel)

theorem root_5512 : RootExcluded 8 (word 8 (5512:Id)) := by
  have eq : word 8 (5512:Id)=Erdos132.ElevenSpectrum.Root5512.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5512 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5512_0) ctx model_5512_0
    (by decide) (by decide) chart (by decide +kernel)

theorem root_5513 : RootExcluded 8 (word 8 (5513:Id)) := by
  have eq : word 8 (5513:Id)=Erdos132.ElevenSpectrum.Root5513.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5513 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5513_0) ctx model_5513_0
    (by decide) (by decide) chart (by decide +kernel)

theorem root_5514 : RootExcluded 8 (word 8 (5514:Id)) := by
  have eq : word 8 (5514:Id)=Erdos132.ElevenSpectrum.Root5514.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5514 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5514_0) ctx model_5514_0
    (by decide) (by decide) chart (by decide +kernel)

theorem root_5515 : RootExcluded 8 (word 8 (5515:Id)) := by
  have eq : word 8 (5515:Id)=Erdos132.ElevenSpectrum.Root5515.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5515 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5515_0) ctx model_5515_0
    (by decide) (by decide) chart (by decide +kernel)

theorem root_5516 : RootExcluded 8 (word 8 (5516:Id)) := by
  have eq : word 8 (5516:Id)=Erdos132.ElevenSpectrum.Root5516.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5516 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5516_0) ctx model_5516_0
    (by decide) (by decide) chart (by decide +kernel)

theorem root_5517 : RootExcluded 8 (word 8 (5517:Id)) := by
  have eq : word 8 (5517:Id)=Erdos132.ElevenSpectrum.Root5517.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5517 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5517_0) ctx
    (by decide) (by decide) model_5517_0 chart (by decide +kernel)

theorem root_5518 : RootExcluded 8 (word 8 (5518:Id)) := by
  have eq : word 8 (5518:Id)=Erdos132.ElevenSpectrum.Root5518.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5518 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5518_0) ctx
    (by decide) (by decide) model_5518_0 chart (by decide +kernel)

theorem root_5519 : RootExcluded 8 (word 8 (5519:Id)) := by
  have eq : word 8 (5519:Id)=Erdos132.ElevenSpectrum.Root5519.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5519 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5519_0) ctx
    (by decide) (by decide) model_5519_0 chart (by decide +kernel)

theorem root_5520 : RootExcluded 8 (word 8 (5520:Id)) := by
  have eq : word 8 (5520:Id)=Erdos132.ElevenSpectrum.Root5520.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5520 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.TwelveEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5520_0) ctx
    (by decide) (by decide) model_5520_0 chart (by decide +kernel)

theorem root_5522 : RootExcluded 9 (word 9 (5522:Id)) := by
  have eq : word 9 (5522:Id)=Erdos132.ElevenSpectrum.Root5522.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5522 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5522_0) ctx model_5522_0
    (by decide) (by decide) chart (by decide +kernel)

theorem root_5523 : RootExcluded 9 (word 9 (5523:Id)) := by
  have eq : word 9 (5523:Id)=Erdos132.ElevenSpectrum.Root5523.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5523 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5523_0) ctx model_5523_0
    (by decide) (by decide) chart (by decide +kernel)

theorem all_eight (j : Id) (lower : 5507≤j.val) (upper : j.val≤5520) :
    RootExcluded 8 (word 8 j) := by
  have cases : j=(5507:Id) ∨ j=(5508:Id) ∨ j=(5509:Id) ∨ j=(5510:Id) ∨ j=(5511:Id) ∨ j=(5512:Id) ∨ j=(5513:Id) ∨ j=(5514:Id) ∨ j=(5515:Id) ∨ j=(5516:Id) ∨ j=(5517:Id) ∨ j=(5518:Id) ∨ j=(5519:Id) ∨ j=(5520:Id) := by
    have : j.val=5507 ∨ j.val=5508 ∨ j.val=5509 ∨ j.val=5510 ∨ j.val=5511 ∨ j.val=5512 ∨ j.val=5513 ∨ j.val=5514 ∨ j.val=5515 ∨ j.val=5516 ∨ j.val=5517 ∨ j.val=5518 ∨ j.val=5519 ∨ j.val=5520 := by omega
    rcases this with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp_all [Fin.ext_iff]
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact root_5507
  · exact root_5508
  · exact root_5509
  · exact root_5510
  · exact root_5511
  · exact root_5512
  · exact root_5513
  · exact root_5514
  · exact root_5515
  · exact root_5516
  · exact root_5517
  · exact root_5518
  · exact root_5519
  · exact root_5520

end Erdos132.TwelvePhysical
#print axioms Erdos132.TwelvePhysical.all_eight
#print axioms Erdos132.TwelvePhysical.root_5522
#print axioms Erdos132.TwelvePhysical.root_5523
