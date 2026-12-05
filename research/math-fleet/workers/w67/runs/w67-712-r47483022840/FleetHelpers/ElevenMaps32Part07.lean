import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs56 : pairFamily 9 46690420807 =
    {{0,1},{0,2},{0,3},{0,7},{1,5},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row56 : RegisteredMap (stage .c32) ⟨46690420807,953410948549531915555485164293058147,[0,1,2,3,5,4,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,5,4,6,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,5,4,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46690420807)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs56, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs57 : pairFamily 9 46690422855 =
    {{0,1},{0,2},{0,3},{0,7},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row57 : RegisteredMap (stage .c32) ⟨46690422855,953410948549531915555485164293058147,[0,1,2,3,5,6,4,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,5,6,4,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,5,6,4,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46690422855)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs57, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs58 : pairFamily 9 46956685134 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,8},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row58 : RegisteredMap (stage .c32) ⟨46956685134,1228997713655666791015021698410589859,[2,3,4,5,8,0,1,6,9,7]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,8,0,1,6,9,7]) ∧ relabel (permFn 9 [2,3,4,5,8,0,1,6,9,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46956685134)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs58, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs59 : pairFamily 9 46956848974 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,7},{2,8},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row59 : RegisteredMap (stage .c32) ⟨46956848974,1192094463611175315614417758961004067,[0,1,7,2,6,4,5,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,7,2,6,4,5,3,9,8]) ∧ relabel (permFn 9 [0,1,7,2,6,4,5,3,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46956848974)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs59, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs60 : pairFamily 9 46960912206 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,5},{2,6},{2,8},{3,7},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row60 : RegisteredMap (stage .c32) ⟨46960912206,1192094463611175315614417758961004067,[0,1,2,7,6,4,5,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,7,6,4,5,3,9,8]) ∧ relabel (permFn 9 [0,1,2,7,6,4,5,3,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46960912206)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs60, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs61 : pairFamily 9 48833571670 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,4},{2,6},{2,8},{3,4},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row61 : RegisteredMap (stage .c32) ⟨48833571670,1228997713655666791015021698410589859,[2,3,4,5,0,8,1,6,9,7]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,0,8,1,6,9,7]) ∧ relabel (permFn 9 [2,3,4,5,0,8,1,6,9,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 48833571670)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs61, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs62 : pairFamily 9 48833801046 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,3},{2,7},{2,8},{3,4},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row62 : RegisteredMap (stage .c32) ⟨48833801046,1192094463611175315614417758961004067,[0,1,7,2,4,6,5,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,7,2,4,6,5,3,9,8]) ∧ relabel (permFn 9 [0,1,7,2,4,6,5,3,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 48833801046)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs62, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs63 : pairFamily 9 48839895894 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,3},{2,4},{2,6},{2,8},{3,7},{3,8},{4,5},{4,6},{4,7},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row63 : RegisteredMap (stage .c32) ⟨48839895894,1192094463611175315614417758961004067,[0,1,2,7,4,6,5,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,7,4,6,5,3,9,8]) ∧ relabel (permFn 9 [0,1,2,7,4,6,5,3,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 48839895894)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs63, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
