import FibreC219Physical
import FibreC311Physical
import FibreC461Physical
import FibreC571Physical
import FibreC679Physical
import FibreC791Physical
import FibreC795Physical
import FibreC797Physical
import FibreC819Physical
import FibreC822Physical
import FibreC870Physical
import FibreC917Physical
import FibreC1133Physical
import FibreC1181Physical
import FibreC1191Physical
import FibreC1205Physical
import FibreC1325Physical
import FibreC1337Physical
import FibreC1351Physical
import FibreC1355Physical
import FibreC1358Physical
import FibreC1385Physical
import FibreC1457Physical
import FibreC1590Physical
import FibreC1635Physical
import FibreC1638Physical
import FibreC1644Physical
import FibreC1733Physical
import FibreC1740Physical
import FibreC1829Physical
import FibreC1834Physical
import FibreC2103Physical
import FibreC2265Physical
import FibreC2277Physical
import FibreC2331Physical
import FibreC2403Physical
import FibreC2439Physical
import FibreC2443Physical
import FibreC2451Physical
import FibreC2457Physical
import FibreC2505Physical
import FibreC2506Physical
import FibreC2587Physical
import FibreC2589Physical
import FibreC2631Physical
import FibreC2638Physical
import FibreC2643Physical
import FibreC2650Physical
import FibreC2674Physical
import FibreC2701Physical
import FibreC2702Physical
import FibreC2710Physical
import FibreC2764Physical
import FibreC2858Physical
import FibreC2865Physical
import FibreC2968Physical
import FibreC3130Physical
import FibreC3155Physical
import FibreC3174Physical
import FibreC3178Physical
import FibreC3211Physical
import FibreC3241Physical
import FibreC3267Physical
import FibreC3270Physical
import FibreC3274Physical
import FibreC3276Physical
import FibreC3349Physical
import FibreC3363Physical
import FibreC3397Physical
import FibreC3468Physical
import FibreC3480Physical
import FibreC3591Physical
import FibreC3621Physical
import FibreC3626Physical
import FibreC3633Physical
import FibreC3668Physical
import FibreC3729Physical
import FibreC3736Physical
import SixSourceTable
import AllSixOpposites

namespace Erdos142Interval90.SixSiteBridge
open FourTermInterval Erdos142Interval90.CentralFibre Erdos142Interval90.SixSiteOpposites

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem all_catalogues : HasCatalogues wordRows :=
  catalogue_cons FibreC219.alternatives (
  catalogue_cons FibreC311.alternatives (
  catalogue_cons FibreC461.alternatives (
  catalogue_cons FibreC571.alternatives (
  catalogue_cons FibreC679.alternatives (
  catalogue_cons FibreC791.alternatives (
  catalogue_cons FibreC795.alternatives (
  catalogue_cons FibreC797.alternatives (
  catalogue_cons FibreC819.alternatives (
  catalogue_cons FibreC822.alternatives (
  catalogue_cons FibreC870.alternatives (
  catalogue_cons FibreC917.alternatives (
  catalogue_cons FibreC1133.alternatives (
  catalogue_cons FibreC1181.alternatives (
  catalogue_cons FibreC1191.alternatives (
  catalogue_cons FibreC1205.alternatives (
  catalogue_cons FibreC1325.alternatives (
  catalogue_cons FibreC1337.alternatives (
  catalogue_cons FibreC1351.alternatives (
  catalogue_cons FibreC1355.alternatives (
  catalogue_cons FibreC1358.alternatives (
  catalogue_cons FibreC1385.alternatives (
  catalogue_cons FibreC1457.alternatives (
  catalogue_cons FibreC1590.alternatives (
  catalogue_cons FibreC1635.alternatives (
  catalogue_cons FibreC1638.alternatives (
  catalogue_cons FibreC1644.alternatives (
  catalogue_cons FibreC1733.alternatives (
  catalogue_cons FibreC1740.alternatives (
  catalogue_cons FibreC1829.alternatives (
  catalogue_cons FibreC1834.alternatives (
  catalogue_cons FibreC2103.alternatives (
  catalogue_cons FibreC2265.alternatives (
  catalogue_cons FibreC2277.alternatives (
  catalogue_cons FibreC2331.alternatives (
  catalogue_cons FibreC2403.alternatives (
  catalogue_cons FibreC2439.alternatives (
  catalogue_cons FibreC2443.alternatives (
  catalogue_cons FibreC2451.alternatives (
  catalogue_cons FibreC2457.alternatives (
  catalogue_cons FibreC2505.alternatives (
  catalogue_cons FibreC2506.alternatives (
  catalogue_cons FibreC2587.alternatives (
  catalogue_cons FibreC2589.alternatives (
  catalogue_cons FibreC2631.alternatives (
  catalogue_cons FibreC2638.alternatives (
  catalogue_cons FibreC2643.alternatives (
  catalogue_cons FibreC2650.alternatives (
  catalogue_cons FibreC2674.alternatives (
  catalogue_cons FibreC2701.alternatives (
  catalogue_cons FibreC2702.alternatives (
  catalogue_cons FibreC2710.alternatives (
  catalogue_cons FibreC2764.alternatives (
  catalogue_cons FibreC2858.alternatives (
  catalogue_cons FibreC2865.alternatives (
  catalogue_cons FibreC2968.alternatives (
  catalogue_cons FibreC3130.alternatives (
  catalogue_cons FibreC3155.alternatives (
  catalogue_cons FibreC3174.alternatives (
  catalogue_cons FibreC3178.alternatives (
  catalogue_cons FibreC3211.alternatives (
  catalogue_cons FibreC3241.alternatives (
  catalogue_cons FibreC3267.alternatives (
  catalogue_cons FibreC3270.alternatives (
  catalogue_cons FibreC3274.alternatives (
  catalogue_cons FibreC3276.alternatives (
  catalogue_cons FibreC3349.alternatives (
  catalogue_cons FibreC3363.alternatives (
  catalogue_cons FibreC3397.alternatives (
  catalogue_cons FibreC3468.alternatives (
  catalogue_cons FibreC3480.alternatives (
  catalogue_cons FibreC3591.alternatives (
  catalogue_cons FibreC3621.alternatives (
  catalogue_cons FibreC3626.alternatives (
  catalogue_cons FibreC3633.alternatives (
  catalogue_cons FibreC3668.alternatives (
  catalogue_cons FibreC3729.alternatives (
  catalogue_cons FibreC3736.alternatives (catalogue_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem all_included :
    wordRows.all (fun row => row.2.all (fun w => decide (w < 2^45 ∧ w ∈ allWords))) = true := by
  decide +kernel

/-- Every one of the 78 six-point sources forbids simultaneous left 21 and right 20. -/
theorem excluded {c : Nat} (member : c ∈ sources) {s : Nat → Bool} (free : Free s 90)
    (selected : RightContains s c) (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False :=
  source_excluded all_catalogues all_excluded all_included member free selected left right

theorem front_cap {s : Nat → Bool} (free : Free s 90) (left : 21 ≤ count s 0 45)
    (right : 20 ≤ count s 45 45) : count s 45 12 ≤ 6 := by
  by_contra greater
  obtain ⟨c, member, on⟩ := dense_front_contains free (by omega)
  exact excluded member free on left right

theorem both_front_caps {s : Nat → Bool} (free : Free s 90) (left : 21 ≤ count s 0 45)
    (right : 21 ≤ count s 45 45) : count s 33 12 ≤ 6 ∧ count s 45 12 ≤ 6 := by
  refine ⟨?_, front_cap free left (by omega)⟩
  have before := Orientation.count_reflect s 90 0 45 (by decide)
  have after := Orientation.count_reflect s 90 45 45 (by decide)
  have centre := Orientation.count_reflect s 90 45 12 (by decide)
  change count (Orientation.reflect 90 s) 0 45 = count s 45 45 at before
  change count (Orientation.reflect 90 s) 45 45 = count s 0 45 at after
  change count (Orientation.reflect 90 s) 45 12 = count s 33 12 at centre
  rw [←centre]
  apply front_cap (Orientation.free_reflect free)
  · omega
  · omega

#print axioms excluded
#print axioms front_cap
#print axioms both_front_caps
end Erdos142Interval90.SixSiteBridge
