import FleetHelpers.ElevenRegister00
import FleetHelpers.ElevenRegister01
import FleetHelpers.ElevenRegister02
import FleetHelpers.ElevenRegister03
import FleetHelpers.ElevenRegister04
import FleetHelpers.ElevenRegister05
import FleetHelpers.ElevenRegister06
import FleetHelpers.ElevenRegister07
import FleetHelpers.ElevenRegister08
import FleetHelpers.ElevenRegister09
import FleetHelpers.ElevenRegister10
import FleetHelpers.ElevenRegister11
import FleetHelpers.ElevenRegister12
import FleetHelpers.ElevenRegister13
import FleetHelpers.ElevenRegister14
import FleetHelpers.ElevenRegister15
import FleetHelpers.ElevenRegister16
import FleetHelpers.ElevenRegister17
import FleetHelpers.ElevenRegister18
import FleetHelpers.ElevenRegister19
import FleetHelpers.ElevenRegister20
import FleetHelpers.ElevenRegister21
import FleetHelpers.ElevenRegister22
import FleetHelpers.ElevenRegister23
import FleetHelpers.ElevenRegister24
import FleetHelpers.ElevenRegister25
import FleetHelpers.ElevenRegister26
import FleetHelpers.ElevenRegister27
import FleetHelpers.ElevenRegister28
import FleetHelpers.ElevenRegister29
import FleetHelpers.ElevenRegister30
import FleetHelpers.ElevenRegister31
import FleetHelpers.ElevenRegister32
import FleetHelpers.ElevenRegister33

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.RegisteredLinks FleetHelpers.StageExtension

theorem aligned (id : CaseID) : Aligned (stage id) := by
  cases id with
  | c0 => exact Check0.aligned
  | c1 => exact Check1.aligned
  | c2 => exact Check2.aligned
  | c3 => exact Check3.aligned
  | c4 => exact Check4.aligned
  | c5 => exact Check5.aligned
  | c6 => exact Check6.aligned
  | c7 => exact Check7.aligned
  | c8 => exact Check8.aligned
  | c9 => exact Check9.aligned
  | c10 => exact Check10.aligned
  | c11 => exact Check11.aligned
  | c12 => exact Check12.aligned
  | c13 => exact Check13.aligned
  | c14 => exact Check14.aligned
  | c15 => exact Check15.aligned
  | c16 => exact Check16.aligned
  | c17 => exact Check17.aligned
  | c18 => exact Check18.aligned
  | c19 => exact Check19.aligned
  | c20 => exact Check20.aligned
  | c21 => exact Check21.aligned
  | c22 => exact Check22.aligned
  | c23 => exact Check23.aligned
  | c24 => exact Check24.aligned
  | c25 => exact Check25.aligned
  | c26 => exact Check26.aligned
  | c27 => exact Check27.aligned
  | c28 => exact Check28.aligned
  | c29 => exact Check29.aligned
  | c30 => exact Check30.aligned
  | c31 => exact Check31.aligned
  | c32 => exact Check32.aligned
  | c33 => exact Check33.aligned
theorem registered (id : CaseID) : Registered (stage id) := by
  cases id with
  | c0 => exact Check0.registered
  | c1 => exact Check1.registered
  | c2 => exact Check2.registered
  | c3 => exact Check3.registered
  | c4 => exact Check4.registered
  | c5 => exact Check5.registered
  | c6 => exact Check6.registered
  | c7 => exact Check7.registered
  | c8 => exact Check8.registered
  | c9 => exact Check9.registered
  | c10 => exact Check10.registered
  | c11 => exact Check11.registered
  | c12 => exact Check12.registered
  | c13 => exact Check13.registered
  | c14 => exact Check14.registered
  | c15 => exact Check15.registered
  | c16 => exact Check16.registered
  | c17 => exact Check17.registered
  | c18 => exact Check18.registered
  | c19 => exact Check19.registered
  | c20 => exact Check20.registered
  | c21 => exact Check21.registered
  | c22 => exact Check22.registered
  | c23 => exact Check23.registered
  | c24 => exact Check24.registered
  | c25 => exact Check25.registered
  | c26 => exact Check26.registered
  | c27 => exact Check27.registered
  | c28 => exact Check28.registered
  | c29 => exact Check29.registered
  | c30 => exact Check30.registered
  | c31 => exact Check31.registered
  | c32 => exact Check32.registered
  | c33 => exact Check33.registered
end FleetHelpers.ElevenBroadCases
