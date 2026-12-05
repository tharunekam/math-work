import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07

namespace FleetHelpers.ElevenBroadCases.Check6
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 63803171737 =
    {{0,1},{0,4},{0,5},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,6},{4,7},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c6) ⟨63803171737,1192084322406373489779205803084590755,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 2809452601659924991112995) (pairFamily 9 63803171737)) =
    family 10 1192084322406373489779205803084590755
  rw [Literals.family_9_2809452601659924991112995, pairs0, Literals.family_10_1192084322406373489779205803084590755]
  decide +kernel

private theorem pairs1 : pairFamily 9 63803182151 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{1,5},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,6},{4,7},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c6) ⟨63803182151,1192084322406373489779205803084590755,[1,0,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,7,8,9]) (extend
    (family 9 2809452601659924991112995) (pairFamily 9 63803182151)) =
    family 10 1192084322406373489779205803084590755
  rw [Literals.family_9_2809452601659924991112995, pairs1, Literals.family_10_1192084322406373489779205803084590755]
  decide +kernel

private theorem pairs2 : pairFamily 9 63803182233 =
    {{0,1},{0,4},{0,5},{0,8},{1,4},{1,5},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,6},{4,7},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c6) ⟨63803182233,1192084322406373494543728335819353763,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 2809452601659924991112995) (pairFamily 9 63803182233)) =
    family 10 1192084322406373494543728335819353763
  rw [Literals.family_9_2809452601659924991112995, pairs2, Literals.family_10_1192084322406373494543728335819353763]
  decide +kernel

private theorem pairs3 : pairFamily 9 63870280518 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c6) ⟨63870280518,1192094463611175315614417758961004067,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 2809452601659924991112995) (pairFamily 9 63870280518)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_2809452601659924991112995, pairs3, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs4 : pairFamily 9 63870280585 =
    {{0,1},{0,4},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c6) ⟨63870280585,1192094463611175315614417776173362851,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 2809452601659924991112995) (pairFamily 9 63870280585)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_2809452601659924991112995, pairs4, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs5 : pairFamily 9 63870280593 =
    {{0,1},{0,5},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c6) ⟨63870280593,1192094463611175315614417776173362851,[0,1,2,3,5,4,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,5,4,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,5,4,6,7,8,9]) (extend
    (family 9 2809452601659924991112995) (pairFamily 9 63870280593)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_2809452601659924991112995, pairs5, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs6 : pairFamily 9 63870288967 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c6) ⟨63870288967,1192094463611175315614417776173362851,[1,0,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,7,8,9]) (extend
    (family 9 2809452601659924991112995) (pairFamily 9 63870288967)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_2809452601659924991112995, pairs6, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs7 : pairFamily 9 63870289991 =
    {{0,1},{0,2},{0,3},{0,7},{1,5},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c6) ⟨63870289991,1192094463611175315614417776173362851,[1,0,2,3,5,4,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,5,4,6,7,8,9]) ∧ relabel (permFn 9 [1,0,2,3,5,4,6,7,8,9]) (extend
    (family 9 2809452601659924991112995) (pairFamily 9 63870289991)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_2809452601659924991112995, pairs7, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check6
