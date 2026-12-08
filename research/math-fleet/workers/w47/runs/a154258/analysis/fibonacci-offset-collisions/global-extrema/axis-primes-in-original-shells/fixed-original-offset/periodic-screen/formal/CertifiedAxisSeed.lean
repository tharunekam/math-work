import CertifiedAxisChunk00
import CertifiedAxisChunk01
import CertifiedAxisChunk02
import CertifiedAxisChunk03
import CertifiedAxisChunk04
import CertifiedAxisChunk05
import CertifiedAxisChunk06
import CertifiedAxisChunk07
import CertifiedAxisChunk08
import CertifiedAxisChunk09
import CertifiedAxisChunk10
import CertifiedAxisChunk11
import CertifiedAxisChunk12
import CertifiedAxisChunk13
import CertifiedAxisChunk14
import CertifiedAxisChunk15
import CertifiedAxisChunk16
import CertifiedAxisChunk17
import CertifiedAxisChunk18
import CertifiedAxisChunk19
import CertifiedAxisChunk20
import CertifiedAxisChunk21
import CertifiedAxisChunk22
import CertifiedAxisChunk23
import CertifiedAxisChunk24
import CertifiedAxisChunk25
import CertifiedAxisChunk26
import CertifiedAxisChunk27
import CertifiedAxisChunk28
import CertifiedAxisChunk29
import CertifiedAxisChunk30
import CertifiedAxisChunk31
import CertifiedAxisChunk32
import CertifiedAxisChunk33
import CertifiedAxisChunk34
import CertifiedAxisChunk35
import CertifiedAxisChunk36
import CertifiedAxisChunk37
import CertifiedAxisChunk38
import CertifiedAxisChunk39
import CertifiedAxisChunk40
import CertifiedAxisChunk41
import CertifiedAxisChunk42
import CertifiedAxisChunk43
import CertifiedAxisChunk44
import CertifiedAxisChunk45
import CertifiedAxisChunk46
import CertifiedAxisChunk47
import CertifiedAxisChunk48
import CertifiedAxisChunk49
import CertifiedAxisChunk50
import CertifiedAxisChunk51
import CertifiedAxisChunk52
import CertifiedAxisChunk53
import CertifiedAxisChunk54
import CertifiedAxisChunk55
import CertifiedAxisChunk56
import CertifiedAxisChunk57
import CertifiedAxisChunk58
import CertifiedAxisChunk59
import CertifiedAxisChunk60
import CertifiedAxisChunk61

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def allChunks : List (List Gate) := [gates00,gates01,gates02,gates03,gates04,gates05,gates06,gates07,gates08,gates09,gates10,gates11,gates12,gates13,gates14,gates15,gates16,gates17,gates18,gates19,gates20,gates21,gates22,gates23,gates24,gates25,gates26,gates27,gates28,gates29,gates30,gates31,gates32,gates33,gates34,gates35,gates36,gates37,gates38,gates39,gates40,gates41,gates42,gates43,gates44,gates45,gates46,gates47,gates48,gates49,gates50,gates51,gates52,gates53,gates54,gates55,gates56,gates57,gates58,gates59,gates60,gates61]

theorem all_indices {n : ℕ} (sq : Bool) (original : n%3∈labelsBase sq)
    (ok : ∀ packet∈allChunks,∀ g∈packet,g.admits sq n) :
    n%9888905459623703186974934643609600000∈labels736 sq := by
  have step00 := part00 sq original (ok gates00 (by decide +kernel))
  have step01 := part01 sq step00 (ok gates01 (by decide +kernel))
  have step02 := part02 sq step01 (ok gates02 (by decide +kernel))
  have step03 := part03 sq step02 (ok gates03 (by decide +kernel))
  have step04 := part04 sq step03 (ok gates04 (by decide +kernel))
  have step05 := part05 sq step04 (ok gates05 (by decide +kernel))
  have step06 := part06 sq step05 (ok gates06 (by decide +kernel))
  have step07 := part07 sq step06 (ok gates07 (by decide +kernel))
  have step08 := part08 sq step07 (ok gates08 (by decide +kernel))
  have step09 := part09 sq step08 (ok gates09 (by decide +kernel))
  have step10 := part10 sq step09 (ok gates10 (by decide +kernel))
  have step11 := part11 sq step10 (ok gates11 (by decide +kernel))
  have step12 := part12 sq step11 (ok gates12 (by decide +kernel))
  have step13 := part13 sq step12 (ok gates13 (by decide +kernel))
  have step14 := part14 sq step13 (ok gates14 (by decide +kernel))
  have step15 := part15 sq step14 (ok gates15 (by decide +kernel))
  have step16 := part16 sq step15 (ok gates16 (by decide +kernel))
  have step17 := part17 sq step16 (ok gates17 (by decide +kernel))
  have step18 := part18 sq step17 (ok gates18 (by decide +kernel))
  have step19 := part19 sq step18 (ok gates19 (by decide +kernel))
  have step20 := part20 sq step19 (ok gates20 (by decide +kernel))
  have step21 := part21 sq step20 (ok gates21 (by decide +kernel))
  have step22 := part22 sq step21 (ok gates22 (by decide +kernel))
  have step23 := part23 sq step22 (ok gates23 (by decide +kernel))
  have step24 := part24 sq step23 (ok gates24 (by decide +kernel))
  have step25 := part25 sq step24 (ok gates25 (by decide +kernel))
  have step26 := part26 sq step25 (ok gates26 (by decide +kernel))
  have step27 := part27 sq step26 (ok gates27 (by decide +kernel))
  have step28 := part28 sq step27 (ok gates28 (by decide +kernel))
  have step29 := part29 sq step28 (ok gates29 (by decide +kernel))
  have step30 := part30 sq step29 (ok gates30 (by decide +kernel))
  have step31 := part31 sq step30 (ok gates31 (by decide +kernel))
  have step32 := part32 sq step31 (ok gates32 (by decide +kernel))
  have step33 := part33 sq step32 (ok gates33 (by decide +kernel))
  have step34 := part34 sq step33 (ok gates34 (by decide +kernel))
  have step35 := part35 sq step34 (ok gates35 (by decide +kernel))
  have step36 := part36 sq step35 (ok gates36 (by decide +kernel))
  have step37 := part37 sq step36 (ok gates37 (by decide +kernel))
  have step38 := part38 sq step37 (ok gates38 (by decide +kernel))
  have step39 := part39 sq step38 (ok gates39 (by decide +kernel))
  have step40 := part40 sq step39 (ok gates40 (by decide +kernel))
  have step41 := part41 sq step40 (ok gates41 (by decide +kernel))
  have step42 := part42 sq step41 (ok gates42 (by decide +kernel))
  have step43 := part43 sq step42 (ok gates43 (by decide +kernel))
  have step44 := part44 sq step43 (ok gates44 (by decide +kernel))
  have step45 := part45 sq step44 (ok gates45 (by decide +kernel))
  have step46 := part46 sq step45 (ok gates46 (by decide +kernel))
  have step47 := part47 sq step46 (ok gates47 (by decide +kernel))
  have step48 := part48 sq step47 (ok gates48 (by decide +kernel))
  have step49 := part49 sq step48 (ok gates49 (by decide +kernel))
  have step50 := part50 sq step49 (ok gates50 (by decide +kernel))
  have step51 := part51 sq step50 (ok gates51 (by decide +kernel))
  have step52 := part52 sq step51 (ok gates52 (by decide +kernel))
  have step53 := part53 sq step52 (ok gates53 (by decide +kernel))
  have step54 := part54 sq step53 (ok gates54 (by decide +kernel))
  have step55 := part55 sq step54 (ok gates55 (by decide +kernel))
  have step56 := part56 sq step55 (ok gates56 (by decide +kernel))
  have step57 := part57 sq step56 (ok gates57 (by decide +kernel))
  have step58 := part58 sq step57 (ok gates58 (by decide +kernel))
  have step59 := part59 sq step58 (ok gates59 (by decide +kernel))
  have step60 := part60 sq step59 (ok gates60 (by decide +kernel))
  have step61 := part61 sq step60 (ok gates61 (by decide +kernel))
  exact step61

#print axioms all_indices
end A154258.AxisDoubling.Seed
