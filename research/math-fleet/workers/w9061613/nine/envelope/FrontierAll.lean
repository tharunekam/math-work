import FrontierPage00
import FrontierPage01
import FrontierPage02
import FrontierPage03
import FrontierPage04
import FrontierPage05
import FrontierPage06
import FrontierPage07
import FrontierPage08
import FrontierPage09
import FrontierPage10
import FrontierPage11
import FrontierPage12
import FrontierPage13
import FrontierPage14
import FrontierPage15
import FrontierPage16
import FrontierPage17
import FrontierPage18
import FrontierPage19
import FrontierPage20
import FrontierPage21
import FrontierPage22
import FrontierPage23
import FrontierPage24
import FrontierPage25
import FrontierPage26
import FrontierPage27
import FrontierPage28
import FrontierPage29
import FrontierPage30
import FrontierPage31
import FrontierPage32
namespace PentominoOrdinaryFrontier

theorem all_pages : spans 33=true := by
  change (((((((((((((((((((((((((((((((((true && span 0 16) && span 16 16) && span 32 16) && span 48 16) && span 64 16) && span 80 16) && span 96 16) && span 112 16) && span 128 16) && span 144 16) && span 160 16) && span 176 16) && span 192 16) && span 208 16) && span 224 16) && span 240 16) && span 256 16) && span 272 16) && span 288 16) && span 304 16) && span 320 16) && span 336 16) && span 352 16) && span 368 16) && span 384 16) && span 400 16) && span 416 16) && span 432 16) && span 448 16) && span 464 16) && span 480 16) && span 496 16) && span 512 16)=true
  simp only [verifiedPage0,verifiedPage1,verifiedPage2,verifiedPage3,verifiedPage4,verifiedPage5,verifiedPage6,verifiedPage7,verifiedPage8,verifiedPage9,verifiedPage10,verifiedPage11,verifiedPage12,verifiedPage13,verifiedPage14,verifiedPage15,verifiedPage16,verifiedPage17,verifiedPage18,verifiedPage19,verifiedPage20,verifiedPage21,verifiedPage22,verifiedPage23,verifiedPage24,verifiedPage25,verifiedPage26,verifiedPage27,verifiedPage28,verifiedPage29,verifiedPage30,verifiedPage31,verifiedPage32,Bool.and_self]

theorem all_certificates (b : Nat) (hb : b<514) : block b=true := by
  have page := spans_index (i:=b/16) all_pages (by omega)
  have local := span_index (i:=b%16) page (Nat.mod_lt _ (by decide))
  have split : 16*(b/16)+b%16=b := by omega
  simpa only [split] using local

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.all_certificates
