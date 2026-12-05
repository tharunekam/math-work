import FleetHelpers.ElevenBroadReject00
import FleetHelpers.ElevenBroadReject01
import FleetHelpers.ElevenBroadReject02
import FleetHelpers.ElevenBroadReject03
import FleetHelpers.ElevenBroadReject04
import FleetHelpers.ElevenBroadReject05
import FleetHelpers.ElevenBroadReject06
import FleetHelpers.ElevenBroadReject07
import FleetHelpers.ElevenBroadReject08
import FleetHelpers.ElevenBroadReject09
import FleetHelpers.ElevenBroadReject10
import FleetHelpers.ElevenBroadReject11
import FleetHelpers.ElevenBroadReject12
import FleetHelpers.ElevenBroadReject13
import FleetHelpers.ElevenBroadReject14
import FleetHelpers.ElevenBroadReject15
import FleetHelpers.ElevenBroadReject16
import FleetHelpers.ElevenBroadReject17
import FleetHelpers.ElevenBroadReject18
import FleetHelpers.ElevenBroadReject19
import FleetHelpers.ElevenBroadReject20
import FleetHelpers.ElevenBroadReject21
import FleetHelpers.ElevenBroadReject22
import FleetHelpers.ElevenBroadReject23
import FleetHelpers.ElevenBroadReject24
import FleetHelpers.ElevenBroadReject25
import FleetHelpers.ElevenBroadReject26
import FleetHelpers.ElevenBroadReject27
import FleetHelpers.ElevenBroadReject28
import FleetHelpers.ElevenBroadReject29
import FleetHelpers.ElevenBroadReject30
import FleetHelpers.ElevenBroadReject31
import FleetHelpers.ElevenBroadReject32
import FleetHelpers.ElevenBroadReject33

namespace FleetHelpers.ElevenBroadCases
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases (Stage Relabel)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem reject (id : CaseID) (x : List Int) : Holds (stage id).model.input x → False := by
  cases id with
  | c0 => exact Case0.reject x
  | c1 => exact Case1.reject x
  | c2 => exact Case2.reject x
  | c3 => exact Case3.reject x
  | c4 => exact Case4.reject x
  | c5 => exact Case5.reject x
  | c6 => exact Case6.reject x
  | c7 => exact Case7.reject x
  | c8 => exact Case8.reject x
  | c9 => exact Case9.reject x
  | c10 => exact Case10.reject x
  | c11 => exact Case11.reject x
  | c12 => exact Case12.reject x
  | c13 => exact Case13.reject x
  | c14 => exact Case14.reject x
  | c15 => exact Case15.reject x
  | c16 => exact Case16.reject x
  | c17 => exact Case17.reject x
  | c18 => exact Case18.reject x
  | c19 => exact Case19.reject x
  | c20 => exact Case20.reject x
  | c21 => exact Case21.reject x
  | c22 => exact Case22.reject x
  | c23 => exact Case23.reject x
  | c24 => exact Case24.reject x
  | c25 => exact Case25.reject x
  | c26 => exact Case26.reject x
  | c27 => exact Case27.reject x
  | c28 => exact Case28.reject x
  | c29 => exact Case29.reject x
  | c30 => exact Case30.reject x
  | c31 => exact Case31.reject x
  | c32 => exact Case32.reject x
  | c33 => exact Case33.reject x

#print axioms reject
end FleetHelpers.ElevenBroadCases
