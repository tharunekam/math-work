import ElevenEightAtlas
import ElevenEightWordBlock
import FieldPhysicalPage17
import FieldPhysicalPage19

namespace Erdos132.ElevenEightRoots
open Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem root_5507 : RootExcluded 8 (word 8 (5507:Id)) := by
  have eq : word 8 (5507:Id)=Erdos132.ElevenSpectrum.Root5507.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5507 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.ElevenEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5507_0) ctx
    (by decide) (by decide) model_5507_0 chart (by decide +kernel)

theorem root_5508 : RootExcluded 8 (word 8 (5508:Id)) := by
  have eq : word 8 (5508:Id)=Erdos132.ElevenSpectrum.Root5508.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5508 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.ElevenEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5508_0) ctx
    (by decide) (by decide) model_5508_0 chart (by decide +kernel)

theorem root_5509 : RootExcluded 8 (word 8 (5509:Id)) := by
  have eq : word 8 (5509:Id)=Erdos132.ElevenSpectrum.Root5509.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5509 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.ElevenEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5509_0) ctx
    (by decide) (by decide) model_5509_0 chart (by decide +kernel)

theorem root_5515 : RootExcluded 8 (word 8 (5515:Id)) := by
  have eq : word 8 (5515:Id)=Erdos132.ElevenSpectrum.Root5515.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5515 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.ElevenEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5515_0) ctx
    (by decide) (by decide) model_5515_0 chart (by decide +kernel)

theorem root_5517 : RootExcluded 8 (word 8 (5517:Id)) := by
  have eq : word 8 (5517:Id)=Erdos132.ElevenSpectrum.Root5517.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5517 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.ElevenEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5517_0) ctx
    (by decide) (by decide) model_5517_0 chart (by decide +kernel)

theorem root_5518 : RootExcluded 8 (word 8 (5518:Id)) := by
  have eq : word 8 (5518:Id)=Erdos132.ElevenSpectrum.Root5518.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5518 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.ElevenEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5518_0) ctx
    (by decide) (by decide) model_5518_0 chart (by decide +kernel)

theorem root_5519 : RootExcluded 8 (word 8 (5519:Id)) := by
  have eq : word 8 (5519:Id)=Erdos132.ElevenSpectrum.Root5519.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5519 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.ElevenEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5519_0) ctx
    (by decide) (by decide) model_5519_0 chart (by decide +kernel)

theorem root_5520 : RootExcluded 8 (word 8 (5520:Id)) := by
  have eq : word 8 (5520:Id)=Erdos132.ElevenSpectrum.Root5520.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5520 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.ElevenEightAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5520_0) ctx
    (by decide) (by decide) model_5520_0 chart (by decide +kernel)

/-- All fourteen listed eight-site maximal cores are physically impossible
under the unmodified eleven-site counterexample assumptions. -/
theorem all_eight (j : Id) (listed : Listed 8 j) : GlobalRootExcluded 8 (word 8 j) := by
  have range : 5507≤j.val ∧ j.val≤5520 := by
    rcases listed with h|h|h|h <;> omega
  have hit : j.val=5507 ∨ j.val=5508 ∨ j.val=5509 ∨ j.val=5510 ∨ j.val=5511 ∨ j.val=5512 ∨ j.val=5513 ∨ j.val=5514 ∨ j.val=5515 ∨ j.val=5516 ∨ j.val=5517 ∨ j.val=5518 ∨ j.val=5519 ∨ j.val=5520 := by omega
  rcases hit with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13
  · have fixed : j=(5507:Id) := Fin.ext h0
    exact fixed.symm ▸ global_of_excluded root_5507
  · have fixed : j=(5508:Id) := Fin.ext h1
    exact fixed.symm ▸ global_of_excluded root_5508
  · have fixed : j=(5509:Id) := Fin.ext h2
    exact fixed.symm ▸ global_of_excluded root_5509
  · have fixed : j=(5510:Id) := Fin.ext h3
    exact fixed.symm ▸ global_of_excluded Erdos132.ElevenEightWords.root_5510
  · have fixed : j=(5511:Id) := Fin.ext h4
    exact fixed.symm ▸ global_of_excluded Erdos132.ElevenEightWords.root_5511
  · have fixed : j=(5512:Id) := Fin.ext h5
    exact fixed.symm ▸ global_of_excluded Erdos132.ElevenEightWords.root_5512
  · have fixed : j=(5513:Id) := Fin.ext h6
    exact fixed.symm ▸ global_of_excluded Erdos132.ElevenEightWords.root_5513
  · have fixed : j=(5514:Id) := Fin.ext h7
    exact fixed.symm ▸ global_of_excluded Erdos132.ElevenEightWords.root_5514
  · have fixed : j=(5515:Id) := Fin.ext h8
    exact fixed.symm ▸ global_of_excluded root_5515
  · have fixed : j=(5516:Id) := Fin.ext h9
    exact fixed.symm ▸ global_of_excluded Erdos132.ElevenEightWords.root_5516
  · have fixed : j=(5517:Id) := Fin.ext h10
    exact fixed.symm ▸ global_of_excluded root_5517
  · have fixed : j=(5518:Id) := Fin.ext h11
    exact fixed.symm ▸ global_of_excluded root_5518
  · have fixed : j=(5519:Id) := Fin.ext h12
    exact fixed.symm ▸ global_of_excluded root_5519
  · have fixed : j=(5520:Id) := Fin.ext h13
    exact fixed.symm ▸ global_of_excluded root_5520
end Erdos132.ElevenEightRoots
#print axioms Erdos132.ElevenEightRoots.root_5509
#print axioms Erdos132.ElevenEightRoots.all_eight
