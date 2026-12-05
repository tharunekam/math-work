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

private theorem pairs32 : pairFamily 9 33068407993 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{3,8},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row32 : RegisteredMap (stage .c32) ⟨33068407993,953410948549531915555485164293058147,[5,6,0,1,2,3,7,9,4,8]⟩ := by
  change Function.Bijective (permFn 9 [5,6,0,1,2,3,7,9,4,8]) ∧ relabel (permFn 9 [5,6,0,1,2,3,7,9,4,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33068407993)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs32, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs33 : pairFamily 9 33069506366 =
    {{0,2},{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,3},{2,7},{2,8},{3,7},{3,8},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row33 : RegisteredMap (stage .c32) ⟨33069506366,1228997713655666791015021698410589859,[4,5,0,1,9,2,3,8,6,7]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,9,2,3,8,6,7]) ∧ relabel (permFn 9 [4,5,0,1,9,2,3,8,6,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33069506366)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs33, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs34 : pairFamily 9 33069506489 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,2},{1,3},{1,4},{1,5},{1,6},{2,3},{2,7},{2,8},{3,7},{3,8},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row34 : RegisteredMap (stage .c32) ⟨33069506489,1192094463611175315614417758961004067,[7,2,4,5,0,1,9,6,3,8]⟩ := by
  change Function.Bijective (permFn 9 [7,2,4,5,0,1,9,6,3,8]) ∧ relabel (permFn 9 [7,2,4,5,0,1,9,6,3,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33069506489)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs34, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs35 : pairFamily 9 33069521983 =
    {{0,1},{0,2},{0,3},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{2,8},{3,7},{3,8},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row35 : RegisteredMap (stage .c32) ⟨33069521983,1192094463611175315614417758961004067,[2,7,4,5,0,1,9,6,3,8]⟩ := by
  change Function.Bijective (permFn 9 [2,7,4,5,0,1,9,6,3,8]) ∧ relabel (permFn 9 [2,7,4,5,0,1,9,6,3,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33069521983)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs35, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs36 : pairFamily 9 36236568398 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{2,8},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,8},{5,6},{7,8}} := by decide +kernel
theorem row36 : RegisteredMap (stage .c32) ⟨36236568398,1192094463611175315614417758961004067,[0,1,2,3,6,4,5,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,6,4,5,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,6,4,5,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 36236568398)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs36, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs37 : pairFamily 9 39992503126 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,4},{2,6},{2,7},{2,8},{3,4},{3,6},{3,7},{3,8},{4,5},{4,6},{5,6},{5,8},{7,8}} := by decide +kernel
theorem row37 : RegisteredMap (stage .c32) ⟨39992503126,1192094463611175315614417758961004067,[0,1,2,3,4,6,5,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,6,5,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,4,6,5,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 39992503126)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs37, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs38 : pairFamily 9 40451747678 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,6},{2,7},{2,8},{3,7},{3,8},{4,6},{4,8},{5,6},{5,8},{7,8}} := by decide +kernel
theorem row38 : RegisteredMap (stage .c32) ⟨40451747678,953410948549531915555485164293058147,[2,3,4,5,0,9,1,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,0,9,1,6,7,8]) ∧ relabel (permFn 9 [2,3,4,5,0,9,1,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 40451747678)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs38, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs39 : pairFamily 9 40459874142 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,7},{2,8},{3,6},{3,7},{3,8},{4,6},{4,8},{5,6},{5,8},{7,8}} := by decide +kernel
theorem row39 : RegisteredMap (stage .c32) ⟨40459874142,953410948549531915555485164293058147,[2,3,5,4,0,9,1,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,4,0,9,1,6,7,8]) ∧ relabel (permFn 9 [2,3,5,4,0,9,1,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 40459874142)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs39, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
