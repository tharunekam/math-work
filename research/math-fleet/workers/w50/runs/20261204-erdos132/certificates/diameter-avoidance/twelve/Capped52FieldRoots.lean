import CappedElevenPrefix
import CappedSevenAtlas
import FieldPhysicalPage12
import FieldPhysicalPage13
import FieldPhysicalPage14
import FieldPhysicalPage15
import FieldPhysicalPage16
import FieldPhysicalPage17
import FieldPhysicalPage18
import FieldPhysicalPage19

namespace Erdos132.CappedEleven
open Erdos132.FieldTables
open Erdos132.FieldTables.CatalogueWord (word)
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem excluded_5472 : RootExcluded 7 (word 7 (5472:Id)) := by
  have eq : word 7 (5472:Id)=Erdos132.ElevenSpectrum.Root5472.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5472 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5472_0) ctx model_5472_0
    indexing_5472_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5473 : RootExcluded 7 (word 7 (5473:Id)) := by
  have eq : word 7 (5473:Id)=Erdos132.ElevenSpectrum.Root5473.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5473 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5473_0) ctx model_5473_0
    indexing_5473_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5474 : RootExcluded 7 (word 7 (5474:Id)) := by
  have eq : word 7 (5474:Id)=Erdos132.ElevenSpectrum.Root5474.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5474 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5474_0) ctx model_5474_0
    indexing_5474_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5475 : RootExcluded 7 (word 7 (5475:Id)) := by
  have eq : word 7 (5475:Id)=Erdos132.ElevenSpectrum.Root5475.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5475 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5475_0) ctx model_5475_0
    indexing_5475_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5476 : RootExcluded 7 (word 7 (5476:Id)) := by
  have eq : word 7 (5476:Id)=Erdos132.ElevenSpectrum.Root5476.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5476 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5476_0) ctx model_5476_0
    indexing_5476_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5477 : RootExcluded 7 (word 7 (5477:Id)) := by
  have eq : word 7 (5477:Id)=Erdos132.ElevenSpectrum.Root5477.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5477 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5477_0) ctx model_5477_0
    indexing_5477_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5478 : RootExcluded 7 (word 7 (5478:Id)) := by
  have eq : word 7 (5478:Id)=Erdos132.ElevenSpectrum.Root5478.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5478 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5478_0) ctx model_5478_0
    indexing_5478_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5479 : RootExcluded 7 (word 7 (5479:Id)) := by
  have eq : word 7 (5479:Id)=Erdos132.ElevenSpectrum.Root5479.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5479 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5479_0) ctx model_5479_0
    indexing_5479_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5480 : RootExcluded 7 (word 7 (5480:Id)) := by
  have eq : word 7 (5480:Id)=Erdos132.ElevenSpectrum.Root5480.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5480 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5480_0) ctx model_5480_0
    indexing_5480_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5481 : RootExcluded 7 (word 7 (5481:Id)) := by
  have eq : word 7 (5481:Id)=Erdos132.ElevenSpectrum.Root5481.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5481 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5481_0) ctx model_5481_0
    indexing_5481_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5482 : RootExcluded 7 (word 7 (5482:Id)) := by
  have eq : word 7 (5482:Id)=Erdos132.ElevenSpectrum.Root5482.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5482 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5482_0) ctx model_5482_0
    indexing_5482_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5484 : RootExcluded 7 (word 7 (5484:Id)) := by
  have eq : word 7 (5484:Id)=Erdos132.ElevenSpectrum.Root5484.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5484 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5484_0) ctx model_5484_0
    indexing_5484_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5485 : RootExcluded 7 (word 7 (5485:Id)) := by
  have eq : word 7 (5485:Id)=Erdos132.ElevenSpectrum.Root5485.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5485 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5485_0) ctx model_5485_0
    indexing_5485_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5486 : RootExcluded 7 (word 7 (5486:Id)) := by
  have eq : word 7 (5486:Id)=Erdos132.ElevenSpectrum.Root5486.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5486 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5486_0) ctx model_5486_0
    indexing_5486_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5487 : RootExcluded 7 (word 7 (5487:Id)) := by
  have eq : word 7 (5487:Id)=Erdos132.ElevenSpectrum.Root5487.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5487 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5487_0) ctx model_5487_0
    indexing_5487_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5488 : RootExcluded 7 (word 7 (5488:Id)) := by
  have eq : word 7 (5488:Id)=Erdos132.ElevenSpectrum.Root5488.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5488 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5488_0) ctx model_5488_0
    indexing_5488_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5489 : RootExcluded 7 (word 7 (5489:Id)) := by
  have eq : word 7 (5489:Id)=Erdos132.ElevenSpectrum.Root5489.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5489 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5489_0) ctx model_5489_0
    indexing_5489_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5490 : RootExcluded 7 (word 7 (5490:Id)) := by
  have eq : word 7 (5490:Id)=Erdos132.ElevenSpectrum.Root5490.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5490 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5490_0) ctx model_5490_0
    indexing_5490_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5491 : RootExcluded 7 (word 7 (5491:Id)) := by
  have eq : word 7 (5491:Id)=Erdos132.ElevenSpectrum.Root5491.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5491 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5491_0) ctx model_5491_0
    indexing_5491_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5492 : RootExcluded 7 (word 7 (5492:Id)) := by
  have eq : word 7 (5492:Id)=Erdos132.ElevenSpectrum.Root5492.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5492 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5492_0) ctx model_5492_0
    indexing_5492_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5493 : RootExcluded 7 (word 7 (5493:Id)) := by
  have eq : word 7 (5493:Id)=Erdos132.ElevenSpectrum.Root5493.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5493 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5493_0) ctx model_5493_0
    indexing_5493_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5494 : RootExcluded 7 (word 7 (5494:Id)) := by
  have eq : word 7 (5494:Id)=Erdos132.ElevenSpectrum.Root5494.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5494 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5494_0) ctx model_5494_0
    indexing_5494_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5495 : RootExcluded 7 (word 7 (5495:Id)) := by
  have eq : word 7 (5495:Id)=Erdos132.ElevenSpectrum.Root5495.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5495 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5495_0) ctx model_5495_0
    indexing_5495_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5496 : RootExcluded 7 (word 7 (5496:Id)) := by
  have eq : word 7 (5496:Id)=Erdos132.ElevenSpectrum.Root5496.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5496 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5496_0) ctx model_5496_0
    indexing_5496_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5497 : RootExcluded 7 (word 7 (5497:Id)) := by
  have eq : word 7 (5497:Id)=Erdos132.ElevenSpectrum.Root5497.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5497 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5497_0) ctx model_5497_0
    indexing_5497_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5498 : RootExcluded 7 (word 7 (5498:Id)) := by
  have eq : word 7 (5498:Id)=Erdos132.ElevenSpectrum.Root5498.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5498 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5498_0) ctx model_5498_0
    indexing_5498_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5499 : RootExcluded 7 (word 7 (5499:Id)) := by
  have eq : word 7 (5499:Id)=Erdos132.ElevenSpectrum.Root5499.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5499 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5499_0) ctx model_5499_0
    indexing_5499_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5500 : RootExcluded 7 (word 7 (5500:Id)) := by
  have eq : word 7 (5500:Id)=Erdos132.ElevenSpectrum.Root5500.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5500 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5500_0) ctx model_5500_0
    indexing_5500_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5501 : RootExcluded 7 (word 7 (5501:Id)) := by
  have eq : word 7 (5501:Id)=Erdos132.ElevenSpectrum.Root5501.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5501 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5501_0) ctx model_5501_0
    indexing_5501_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5502 : RootExcluded 7 (word 7 (5502:Id)) := by
  have eq : word 7 (5502:Id)=Erdos132.ElevenSpectrum.Root5502.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5502 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5502_0) ctx model_5502_0
    indexing_5502_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5503 : RootExcluded 7 (word 7 (5503:Id)) := by
  have eq : word 7 (5503:Id)=Erdos132.ElevenSpectrum.Root5503.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5503 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5503_0) ctx model_5503_0
    indexing_5503_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5504 : RootExcluded 7 (word 7 (5504:Id)) := by
  have eq : word 7 (5504:Id)=Erdos132.ElevenSpectrum.Root5504.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5504 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact Erdos132.CappedSevenAtlas.exclude (m:=Erdos132.FieldSpoke.Data.r5504_0) ctx
    (by decide) (by decide) model_5504_0 chart (by decide +kernel)

theorem excluded_5505 : RootExcluded 7 (word 7 (5505:Id)) := by
  have eq : word 7 (5505:Id)=Erdos132.ElevenSpectrum.Root5505.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5505 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5505_0) ctx model_5505_0
    indexing_5505_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5506 : RootExcluded 7 (word 7 (5506:Id)) := by
  have eq : word 7 (5506:Id)=Erdos132.ElevenSpectrum.Root5506.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5506 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5506_0) ctx model_5506_0
    indexing_5506_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5507 : RootExcluded 8 (word 8 (5507:Id)) := by
  have eq : word 8 (5507:Id)=Erdos132.ElevenSpectrum.Root5507.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5507 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5507_0) ctx model_5507_0
    indexing_5507_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5508 : RootExcluded 8 (word 8 (5508:Id)) := by
  have eq : word 8 (5508:Id)=Erdos132.ElevenSpectrum.Root5508.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5508 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5508_0) ctx model_5508_0
    indexing_5508_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5509 : RootExcluded 8 (word 8 (5509:Id)) := by
  have eq : word 8 (5509:Id)=Erdos132.ElevenSpectrum.Root5509.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5509 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5509_0) ctx model_5509_0
    indexing_5509_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5510 : RootExcluded 8 (word 8 (5510:Id)) := by
  have eq : word 8 (5510:Id)=Erdos132.ElevenSpectrum.Root5510.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5510 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5510_0) ctx model_5510_0
    indexing_5510_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5511 : RootExcluded 8 (word 8 (5511:Id)) := by
  have eq : word 8 (5511:Id)=Erdos132.ElevenSpectrum.Root5511.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5511 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5511_0) ctx model_5511_0
    indexing_5511_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5512 : RootExcluded 8 (word 8 (5512:Id)) := by
  have eq : word 8 (5512:Id)=Erdos132.ElevenSpectrum.Root5512.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5512 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5512_0) ctx model_5512_0
    indexing_5512_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5513 : RootExcluded 8 (word 8 (5513:Id)) := by
  have eq : word 8 (5513:Id)=Erdos132.ElevenSpectrum.Root5513.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5513 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5513_0) ctx model_5513_0
    indexing_5513_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5514 : RootExcluded 8 (word 8 (5514:Id)) := by
  have eq : word 8 (5514:Id)=Erdos132.ElevenSpectrum.Root5514.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5514 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5514_0) ctx model_5514_0
    indexing_5514_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5515 : RootExcluded 8 (word 8 (5515:Id)) := by
  have eq : word 8 (5515:Id)=Erdos132.ElevenSpectrum.Root5515.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5515 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5515_0) ctx model_5515_0
    indexing_5515_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5516 : RootExcluded 8 (word 8 (5516:Id)) := by
  have eq : word 8 (5516:Id)=Erdos132.ElevenSpectrum.Root5516.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5516 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5516_0) ctx model_5516_0
    indexing_5516_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5517 : RootExcluded 8 (word 8 (5517:Id)) := by
  have eq : word 8 (5517:Id)=Erdos132.ElevenSpectrum.Root5517.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5517 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5517_0) ctx model_5517_0
    indexing_5517_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5518 : RootExcluded 8 (word 8 (5518:Id)) := by
  have eq : word 8 (5518:Id)=Erdos132.ElevenSpectrum.Root5518.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5518 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5518_0) ctx model_5518_0
    indexing_5518_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5519 : RootExcluded 8 (word 8 (5519:Id)) := by
  have eq : word 8 (5519:Id)=Erdos132.ElevenSpectrum.Root5519.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5519 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5519_0) ctx model_5519_0
    indexing_5519_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5520 : RootExcluded 8 (word 8 (5520:Id)) := by
  have eq : word 8 (5520:Id)=Erdos132.ElevenSpectrum.Root5520.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5520 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5520_0) ctx model_5520_0
    indexing_5520_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5521 : RootExcluded 9 (word 9 (5521:Id)) := by
  have eq : word 9 (5521:Id)=Erdos132.ElevenSpectrum.Root5521.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5521 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5521_0) ctx model_5521_0
    indexing_5521_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5522 : RootExcluded 9 (word 9 (5522:Id)) := by
  have eq : word 9 (5522:Id)=Erdos132.ElevenSpectrum.Root5522.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5522 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5522_0) ctx model_5522_0
    indexing_5522_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5523 : RootExcluded 9 (word 9 (5523:Id)) := by
  have eq : word 9 (5523:Id)=Erdos132.ElevenSpectrum.Root5523.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5523 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5523_0) ctx model_5523_0
    indexing_5523_0 (by decide) (by decide) chart (by decide +kernel)

theorem excluded_5524 : RootExcluded 9 (word 9 (5524:Id)) := by
  have eq : word 9 (5524:Id)=Erdos132.ElevenSpectrum.Root5524.spectrum.word := by decide +kernel
  rw [eq]
  intro A x R ctx old
  have chart := Erdos132.FieldReparam.Gram.physical_5524 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  exact prefix_excludes (m:=Erdos132.FieldSpoke.Data.r5524_0) ctx model_5524_0
    indexing_5524_0 (by decide) (by decide) chart (by decide +kernel)

end Erdos132.CappedEleven
#print axioms Erdos132.CappedEleven.excluded_5472
#print axioms Erdos132.CappedEleven.excluded_5473
#print axioms Erdos132.CappedEleven.excluded_5474
#print axioms Erdos132.CappedEleven.excluded_5475
#print axioms Erdos132.CappedEleven.excluded_5476
#print axioms Erdos132.CappedEleven.excluded_5477
#print axioms Erdos132.CappedEleven.excluded_5478
#print axioms Erdos132.CappedEleven.excluded_5479
#print axioms Erdos132.CappedEleven.excluded_5480
#print axioms Erdos132.CappedEleven.excluded_5481
#print axioms Erdos132.CappedEleven.excluded_5482
#print axioms Erdos132.CappedEleven.excluded_5484
#print axioms Erdos132.CappedEleven.excluded_5485
#print axioms Erdos132.CappedEleven.excluded_5486
#print axioms Erdos132.CappedEleven.excluded_5487
#print axioms Erdos132.CappedEleven.excluded_5488
#print axioms Erdos132.CappedEleven.excluded_5489
#print axioms Erdos132.CappedEleven.excluded_5490
#print axioms Erdos132.CappedEleven.excluded_5491
#print axioms Erdos132.CappedEleven.excluded_5492
#print axioms Erdos132.CappedEleven.excluded_5493
#print axioms Erdos132.CappedEleven.excluded_5494
#print axioms Erdos132.CappedEleven.excluded_5495
#print axioms Erdos132.CappedEleven.excluded_5496
#print axioms Erdos132.CappedEleven.excluded_5497
#print axioms Erdos132.CappedEleven.excluded_5498
#print axioms Erdos132.CappedEleven.excluded_5499
#print axioms Erdos132.CappedEleven.excluded_5500
#print axioms Erdos132.CappedEleven.excluded_5501
#print axioms Erdos132.CappedEleven.excluded_5502
#print axioms Erdos132.CappedEleven.excluded_5503
#print axioms Erdos132.CappedEleven.excluded_5504
#print axioms Erdos132.CappedEleven.excluded_5505
#print axioms Erdos132.CappedEleven.excluded_5506
#print axioms Erdos132.CappedEleven.excluded_5507
#print axioms Erdos132.CappedEleven.excluded_5508
#print axioms Erdos132.CappedEleven.excluded_5509
#print axioms Erdos132.CappedEleven.excluded_5510
#print axioms Erdos132.CappedEleven.excluded_5511
#print axioms Erdos132.CappedEleven.excluded_5512
#print axioms Erdos132.CappedEleven.excluded_5513
#print axioms Erdos132.CappedEleven.excluded_5514
#print axioms Erdos132.CappedEleven.excluded_5515
#print axioms Erdos132.CappedEleven.excluded_5516
#print axioms Erdos132.CappedEleven.excluded_5517
#print axioms Erdos132.CappedEleven.excluded_5518
#print axioms Erdos132.CappedEleven.excluded_5519
#print axioms Erdos132.CappedEleven.excluded_5520
#print axioms Erdos132.CappedEleven.excluded_5521
#print axioms Erdos132.CappedEleven.excluded_5522
#print axioms Erdos132.CappedEleven.excluded_5523
#print axioms Erdos132.CappedEleven.excluded_5524
