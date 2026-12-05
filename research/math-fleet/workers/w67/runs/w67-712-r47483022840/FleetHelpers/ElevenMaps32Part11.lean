import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs88 : pairFamily 9 56404532347 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{0,7},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row88 : RegisteredMap (stage .c32) ⟨56404532347,1192094463611175315614417758961004067,[2,7,4,6,0,1,9,5,3,8]⟩ := by
  change Function.Bijective (permFn 9 [2,7,4,6,0,1,9,5,3,8]) ∧ relabel (permFn 9 [2,7,4,6,0,1,9,5,3,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56404532347)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs88, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs89 : pairFamily 9 56422809212 =
    {{0,3},{0,4},{0,5},{0,6},{0,7},{1,3},{1,4},{1,5},{1,6},{1,7},{2,3},{2,4},{2,5},{2,6},{2,7},{3,7},{3,8},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row89 : RegisteredMap (stage .c32) ⟨56422809212,1228997713655666791015021698410589859,[4,5,8,0,9,2,3,1,6,7]⟩ := by
  change Function.Bijective (permFn 9 [4,5,8,0,9,2,3,1,6,7]) ∧ relabel (permFn 9 [4,5,8,0,9,2,3,1,6,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56422809212)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs89, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs90 : pairFamily 9 56422809273 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,3},{1,4},{1,5},{1,6},{1,7},{2,3},{2,4},{2,5},{2,6},{2,7},{3,7},{3,8},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row90 : RegisteredMap (stage .c32) ⟨56422809273,1192094463611175315614417758961004067,[7,2,6,4,0,1,9,5,3,8]⟩ := by
  change Function.Bijective (permFn 9 [7,2,6,4,0,1,9,5,3,8]) ∧ relabel (permFn 9 [7,2,6,4,0,1,9,5,3,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56422809273)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs90, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs91 : pairFamily 9 56422816893 =
    {{0,1},{0,3},{0,4},{0,5},{0,6},{0,7},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{2,7},{3,7},{3,8},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row91 : RegisteredMap (stage .c32) ⟨56422816893,1192094463611175315614417758961004067,[2,7,6,4,0,1,9,5,3,8]⟩ := by
  change Function.Bijective (permFn 9 [2,7,6,4,0,1,9,5,3,8]) ∧ relabel (permFn 9 [2,7,6,4,0,1,9,5,3,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56422816893)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs91, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs92 : pairFamily 9 56423399294 =
    {{0,2},{0,3},{0,4},{0,5},{0,6},{0,7},{1,2},{1,3},{1,4},{1,5},{1,6},{1,7},{2,3},{2,7},{2,8},{3,7},{3,8},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row92 : RegisteredMap (stage .c32) ⟨56423399294,658007160032504233432924976419942051,[4,5,0,1,9,2,3,8,6,7]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,9,2,3,8,6,7]) ∧ relabel (permFn 9 [4,5,0,1,9,2,3,8,6,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56423399294)) =
    family 10 658007160032504233432924976419942051
  rw [Literals.family_9_17916298368533164046874403, pairs92, Literals.family_10_658007160032504233432924976419942051]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
