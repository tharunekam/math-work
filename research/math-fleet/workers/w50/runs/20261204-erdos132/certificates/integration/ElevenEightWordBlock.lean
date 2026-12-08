import ElevenOutsideWords
import FieldPhysicalPage18

namespace Erdos132.ElevenEightWords
open Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
open Erdos132.ElevenOutsideWords
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

/-- At most zero recognized exterior spoke words are available for three distinct sites. -/
theorem root_5510 : RootExcluded 8 (word 8 (5510 : Id)) := by
  have code : word 8 (5510 : Id)=Erdos132.ElevenSpectrum.Root5510.spectrum.word := by decide +kernel
  rw [code]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5510 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5510_0) ctx model_5510_0
    (by decide) (by decide) chart (by decide +kernel)

/-- At most zero recognized exterior spoke words are available for three distinct sites. -/
theorem root_5511 : RootExcluded 8 (word 8 (5511 : Id)) := by
  have code : word 8 (5511 : Id)=Erdos132.ElevenSpectrum.Root5511.spectrum.word := by decide +kernel
  rw [code]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5511 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5511_0) ctx model_5511_0
    (by decide) (by decide) chart (by decide +kernel)

/-- At most zero recognized exterior spoke words are available for three distinct sites. -/
theorem root_5512 : RootExcluded 8 (word 8 (5512 : Id)) := by
  have code : word 8 (5512 : Id)=Erdos132.ElevenSpectrum.Root5512.spectrum.word := by decide +kernel
  rw [code]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5512 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5512_0) ctx model_5512_0
    (by decide) (by decide) chart (by decide +kernel)

/-- At most zero recognized exterior spoke words are available for three distinct sites. -/
theorem root_5513 : RootExcluded 8 (word 8 (5513 : Id)) := by
  have code : word 8 (5513 : Id)=Erdos132.ElevenSpectrum.Root5513.spectrum.word := by decide +kernel
  rw [code]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5513 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5513_0) ctx model_5513_0
    (by decide) (by decide) chart (by decide +kernel)

/-- At most one recognized exterior spoke word is available for three distinct sites. -/
theorem root_5514 : RootExcluded 8 (word 8 (5514 : Id)) := by
  have code : word 8 (5514 : Id)=Erdos132.ElevenSpectrum.Root5514.spectrum.word := by decide +kernel
  rw [code]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5514 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5514_0) ctx model_5514_0
    (by decide) (by decide) chart (by decide +kernel)

/-- At most one recognized exterior spoke word is available for three distinct sites. -/
theorem root_5516 : RootExcluded 8 (word 8 (5516 : Id)) := by
  have code : word 8 (5516 : Id)=Erdos132.ElevenSpectrum.Root5516.spectrum.word := by decide +kernel
  rw [code]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5516 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact insufficient (m:=Erdos132.FieldSpoke.Data.r5516_0) ctx model_5516_0
    (by decide) (by decide) chart (by decide +kernel)

theorem block_5510_5514 (j : Id) (lo : 5510≤j.val) (hi : j.val≤5514) :
    GlobalRootExcluded 8 (word 8 j) := by
  have hit : j.val=5510 ∨ j.val=5511 ∨ j.val=5512 ∨ j.val=5513 ∨ j.val=5514 := by omega
  rcases hit with a|b|c|d|e
  · have fix : j=(5510:Id) := Fin.ext a
    exact fix.symm ▸ global_of_excluded root_5510
  · have fix : j=(5511:Id) := Fin.ext b
    exact fix.symm ▸ global_of_excluded root_5511
  · have fix : j=(5512:Id) := Fin.ext c
    exact fix.symm ▸ global_of_excluded root_5512
  · have fix : j=(5513:Id) := Fin.ext d
    exact fix.symm ▸ global_of_excluded root_5513
  · have fix : j=(5514:Id) := Fin.ext e
    exact fix.symm ▸ global_of_excluded root_5514
theorem extra_5516 : GlobalRootExcluded 8 (word 8 (5516 : Id)) := global_of_excluded root_5516

end Erdos132.ElevenEightWords
#print axioms Erdos132.ElevenEightWords.block_5510_5514
#print axioms Erdos132.ElevenEightWords.extra_5516
