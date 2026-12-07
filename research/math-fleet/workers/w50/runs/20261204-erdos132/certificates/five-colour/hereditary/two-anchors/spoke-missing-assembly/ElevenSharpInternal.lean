import InternalHitPages
import ExactInternalIntegration
import CircleSpokeOrders
import ElevenInternalExtremizer

namespace Erdos132.ExactInternalRows
open Erdos132.CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 500000

def atEleven : Row:=⟨11,331,74,2⟩
private theorem page11_0 : page atEleven 0 32=true := by decide +kernel
private theorem page11_32 : page atEleven 32 32=true := by decide +kernel
private theorem page11_64 : page atEleven 64 32=true := by decide +kernel
private theorem page11_96 : page atEleven 96 32=true := by decide +kernel
private theorem page11_128 : page atEleven 128 32=true := by decide +kernel
private theorem page11_160 : page atEleven 160 32=true := by decide +kernel
private theorem page11_192 : page atEleven 192 32=true := by decide +kernel
private theorem page11_224 : page atEleven 224 32=true := by decide +kernel
private theorem page11_256 : page atEleven 256 32=true := by decide +kernel
private theorem page11_288 : page atEleven 288 32=true := by decide +kernel
private theorem page11_320 : page atEleven 320 11=true := by decide +kernel
theorem checked_eleven : certified atEleven=true := by
  apply certify _ (by decide +kernel) (by decide +kernel)
  intro d hd x hx
  change x<331 at hx
  by_cases h0 : x<32
  · exact from_page _ 0 32 page11_0 hd (by omega) (by omega)
  by_cases h32 : x<64
  · exact from_page _ 32 32 page11_32 hd (by omega) (by omega)
  by_cases h64 : x<96
  · exact from_page _ 64 32 page11_64 hd (by omega) (by omega)
  by_cases h96 : x<128
  · exact from_page _ 96 32 page11_96 hd (by omega) (by omega)
  by_cases h128 : x<160
  · exact from_page _ 128 32 page11_128 hd (by omega) (by omega)
  by_cases h160 : x<192
  · exact from_page _ 160 32 page11_160 hd (by omega) (by omega)
  by_cases h192 : x<224
  · exact from_page _ 192 32 page11_192 hd (by omega) (by omega)
  by_cases h224 : x<256
  · exact from_page _ 224 32 page11_224 hd (by omega) (by omega)
  by_cases h256 : x<288
  · exact from_page _ 256 32 page11_256 hd (by omega) (by omega)
  by_cases h288 : x<320
  · exact from_page _ 288 32 page11_288 hd (by omega) (by omega)
  exact from_page _ 320 11 page11_320 hd (by omega) (by omega)

end Erdos132.ExactInternalRows

namespace Erdos132.ExactInternalIntegration
open Erdos132.ExactInternalRows Erdos132.ExplicitOldSpoke
theorem exact11 {z : ℂ} (prim : IsPrimitiveRoot z 11) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 11 z p).card=2 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 11 z q).card≤2 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 11 z p).card=2 ∧ _
  obtain ⟨hp,large,positive,root⟩:=CircleSpokeOrders.reflects atEleven (by decide +kernel)
  letI : Fact atEleven.prime.Prime:=⟨hp⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 11 z q).card≤2 :=
    nat_cap atEleven checked_eleven large positive (by decide) prim root q nc oc
  obtain ⟨nc,oc,lower⟩:=Order11.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

end Erdos132.ExactInternalIntegration
#print axioms Erdos132.ExactInternalRows.checked_eleven
#print axioms Erdos132.ExactInternalIntegration.exact11
