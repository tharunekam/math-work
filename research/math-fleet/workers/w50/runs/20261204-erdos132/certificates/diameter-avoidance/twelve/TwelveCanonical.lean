import CappedActualObservers
import CappedHexUnitCount
import CappedHeptagonMoments
import Capped52FieldRoots
import TwelveCappedConclusion

namespace Erdos132.CappedEleven
open Erdos132.FieldTables.CatalogueWord (word)
open Erdos132.Coverage.Catalogue (Id)
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (rareDistances)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem excluded_5471 : RootExcluded 7 (word 7 (5471:Id)) := by
  have raw : word 7 (5471:Id)=Erdos132.CappedStar.model .hex := by decide +kernel
  rw [raw]
  intro A x R ctx table
  exact hex_excludes_of_unit_spoke ctx table (Erdos132.CappedStar.hex_unit_partner ctx table)

theorem excluded_5483 : RootExcluded 7 (word 7 (5483:Id)) := by
  have raw : word 7 (5483:Id)=Erdos132.CappedStar.model .hept := by decide +kernel
  rw [raw]
  intro A x R ctx table
  exact hept_excludes_of_three_radii ctx table (Erdos132.CappedStar.hept_three ctx table)

theorem seven_roots (j : Id) (lo : 5471≤j.val) (hi : j.val≤5506) :
    RootExcluded 7 (word 7 j) := by
  by_cases h5471 : j.val=5471
  · have eq : j=(5471:Id) := Fin.ext h5471
    rw [eq]
    exact excluded_5471
  by_cases h5472 : j.val=5472
  · have eq : j=(5472:Id) := Fin.ext h5472
    rw [eq]
    exact excluded_5472
  by_cases h5473 : j.val=5473
  · have eq : j=(5473:Id) := Fin.ext h5473
    rw [eq]
    exact excluded_5473
  by_cases h5474 : j.val=5474
  · have eq : j=(5474:Id) := Fin.ext h5474
    rw [eq]
    exact excluded_5474
  by_cases h5475 : j.val=5475
  · have eq : j=(5475:Id) := Fin.ext h5475
    rw [eq]
    exact excluded_5475
  by_cases h5476 : j.val=5476
  · have eq : j=(5476:Id) := Fin.ext h5476
    rw [eq]
    exact excluded_5476
  by_cases h5477 : j.val=5477
  · have eq : j=(5477:Id) := Fin.ext h5477
    rw [eq]
    exact excluded_5477
  by_cases h5478 : j.val=5478
  · have eq : j=(5478:Id) := Fin.ext h5478
    rw [eq]
    exact excluded_5478
  by_cases h5479 : j.val=5479
  · have eq : j=(5479:Id) := Fin.ext h5479
    rw [eq]
    exact excluded_5479
  by_cases h5480 : j.val=5480
  · have eq : j=(5480:Id) := Fin.ext h5480
    rw [eq]
    exact excluded_5480
  by_cases h5481 : j.val=5481
  · have eq : j=(5481:Id) := Fin.ext h5481
    rw [eq]
    exact excluded_5481
  by_cases h5482 : j.val=5482
  · have eq : j=(5482:Id) := Fin.ext h5482
    rw [eq]
    exact excluded_5482
  by_cases h5483 : j.val=5483
  · have eq : j=(5483:Id) := Fin.ext h5483
    rw [eq]
    exact excluded_5483
  by_cases h5484 : j.val=5484
  · have eq : j=(5484:Id) := Fin.ext h5484
    rw [eq]
    exact excluded_5484
  by_cases h5485 : j.val=5485
  · have eq : j=(5485:Id) := Fin.ext h5485
    rw [eq]
    exact excluded_5485
  by_cases h5486 : j.val=5486
  · have eq : j=(5486:Id) := Fin.ext h5486
    rw [eq]
    exact excluded_5486
  by_cases h5487 : j.val=5487
  · have eq : j=(5487:Id) := Fin.ext h5487
    rw [eq]
    exact excluded_5487
  by_cases h5488 : j.val=5488
  · have eq : j=(5488:Id) := Fin.ext h5488
    rw [eq]
    exact excluded_5488
  by_cases h5489 : j.val=5489
  · have eq : j=(5489:Id) := Fin.ext h5489
    rw [eq]
    exact excluded_5489
  by_cases h5490 : j.val=5490
  · have eq : j=(5490:Id) := Fin.ext h5490
    rw [eq]
    exact excluded_5490
  by_cases h5491 : j.val=5491
  · have eq : j=(5491:Id) := Fin.ext h5491
    rw [eq]
    exact excluded_5491
  by_cases h5492 : j.val=5492
  · have eq : j=(5492:Id) := Fin.ext h5492
    rw [eq]
    exact excluded_5492
  by_cases h5493 : j.val=5493
  · have eq : j=(5493:Id) := Fin.ext h5493
    rw [eq]
    exact excluded_5493
  by_cases h5494 : j.val=5494
  · have eq : j=(5494:Id) := Fin.ext h5494
    rw [eq]
    exact excluded_5494
  by_cases h5495 : j.val=5495
  · have eq : j=(5495:Id) := Fin.ext h5495
    rw [eq]
    exact excluded_5495
  by_cases h5496 : j.val=5496
  · have eq : j=(5496:Id) := Fin.ext h5496
    rw [eq]
    exact excluded_5496
  by_cases h5497 : j.val=5497
  · have eq : j=(5497:Id) := Fin.ext h5497
    rw [eq]
    exact excluded_5497
  by_cases h5498 : j.val=5498
  · have eq : j=(5498:Id) := Fin.ext h5498
    rw [eq]
    exact excluded_5498
  by_cases h5499 : j.val=5499
  · have eq : j=(5499:Id) := Fin.ext h5499
    rw [eq]
    exact excluded_5499
  by_cases h5500 : j.val=5500
  · have eq : j=(5500:Id) := Fin.ext h5500
    rw [eq]
    exact excluded_5500
  by_cases h5501 : j.val=5501
  · have eq : j=(5501:Id) := Fin.ext h5501
    rw [eq]
    exact excluded_5501
  by_cases h5502 : j.val=5502
  · have eq : j=(5502:Id) := Fin.ext h5502
    rw [eq]
    exact excluded_5502
  by_cases h5503 : j.val=5503
  · have eq : j=(5503:Id) := Fin.ext h5503
    rw [eq]
    exact excluded_5503
  by_cases h5504 : j.val=5504
  · have eq : j=(5504:Id) := Fin.ext h5504
    rw [eq]
    exact excluded_5504
  by_cases h5505 : j.val=5505
  · have eq : j=(5505:Id) := Fin.ext h5505
    rw [eq]
    exact excluded_5505
  have eq : j=(5506:Id) := Fin.ext (by change j.val=5506; omega)
  rw [eq]
  exact excluded_5506

theorem eight_roots (j : Id) (lo : 5507≤j.val) (hi : j.val≤5520) :
    RootExcluded 8 (word 8 j) := by
  by_cases h5507 : j.val=5507
  · have eq : j=(5507:Id) := Fin.ext h5507
    rw [eq]
    exact excluded_5507
  by_cases h5508 : j.val=5508
  · have eq : j=(5508:Id) := Fin.ext h5508
    rw [eq]
    exact excluded_5508
  by_cases h5509 : j.val=5509
  · have eq : j=(5509:Id) := Fin.ext h5509
    rw [eq]
    exact excluded_5509
  by_cases h5510 : j.val=5510
  · have eq : j=(5510:Id) := Fin.ext h5510
    rw [eq]
    exact excluded_5510
  by_cases h5511 : j.val=5511
  · have eq : j=(5511:Id) := Fin.ext h5511
    rw [eq]
    exact excluded_5511
  by_cases h5512 : j.val=5512
  · have eq : j=(5512:Id) := Fin.ext h5512
    rw [eq]
    exact excluded_5512
  by_cases h5513 : j.val=5513
  · have eq : j=(5513:Id) := Fin.ext h5513
    rw [eq]
    exact excluded_5513
  by_cases h5514 : j.val=5514
  · have eq : j=(5514:Id) := Fin.ext h5514
    rw [eq]
    exact excluded_5514
  by_cases h5515 : j.val=5515
  · have eq : j=(5515:Id) := Fin.ext h5515
    rw [eq]
    exact excluded_5515
  by_cases h5516 : j.val=5516
  · have eq : j=(5516:Id) := Fin.ext h5516
    rw [eq]
    exact excluded_5516
  by_cases h5517 : j.val=5517
  · have eq : j=(5517:Id) := Fin.ext h5517
    rw [eq]
    exact excluded_5517
  by_cases h5518 : j.val=5518
  · have eq : j=(5518:Id) := Fin.ext h5518
    rw [eq]
    exact excluded_5518
  by_cases h5519 : j.val=5519
  · have eq : j=(5519:Id) := Fin.ext h5519
    rw [eq]
    exact excluded_5519
  have eq : j=(5520:Id) := Fin.ext (by change j.val=5520; omega)
  rw [eq]
  exact excluded_5520

theorem nine_roots (j : Id) (lo : 5521≤j.val) (hi : j.val≤5524) :
    RootExcluded 9 (word 9 j) := by
  by_cases h5521 : j.val=5521
  · have eq : j=(5521:Id) := Fin.ext h5521
    rw [eq]
    exact excluded_5521
  by_cases h5522 : j.val=5522
  · have eq : j=(5522:Id) := Fin.ext h5522
    rw [eq]
    exact excluded_5522
  by_cases h5523 : j.val=5523
  · have eq : j=(5523:Id) := Fin.ext h5523
    rw [eq]
    exact excluded_5523
  have eq : j=(5524:Id) := Fin.ext (by change j.val=5524; omega)
  rw [eq]
  exact excluded_5524

/-- Every twelve-point planar set determines at least two distances occurring on at
most twelve unordered pairs, in the original Erdős problem's definition. -/
theorem twelve_rare_distances (A : Finset Plane) (size : A.card=12) :
    2≤(rareDistances A).card := twelve_of_capped_roots seven_roots eight_roots nine_roots A size

end Erdos132.CappedEleven
#print axioms Erdos132.CappedEleven.excluded_5471
#print axioms Erdos132.CappedEleven.excluded_5483
#print axioms Erdos132.CappedEleven.seven_roots
#print axioms Erdos132.CappedEleven.eight_roots
#print axioms Erdos132.CappedEleven.nine_roots
#print axioms Erdos132.CappedEleven.twelve_rare_distances
