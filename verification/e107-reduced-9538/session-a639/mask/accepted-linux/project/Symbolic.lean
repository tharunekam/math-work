import Block0
import Block1
import Block2
import Block3
import Block4
import Block5
import Block6
import Block7
import Block8
import Block9
import Block10
import Block11
import Block12
import Block13
import Block14
import Block15
import Block16
import Block17
import Block18
import Block19
import Block20
import Block21
import Block22
import Block23
import Block24
import Block25
import Block26
import Block27
import Block28
import Block29
import Block30
import Block31
import Block32
import Block33
import Block34
import Block35
import Block36
import Block37
import Block38
import Block39
import Block40
import Block41
import Block42
import Block43
import Block44
import Block45
import Block46
import Block47
import Block48
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem allBlocks : K 0 0 26849 9538 rows := by
  have h := join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (b0) b1) b2) b3) b4) b5) b6) b7) b8) b9) b10) b11) b12) b13) b14) b15) b16) b17) b18) b19) b20) b21) b22) b23) b24) b25) b26) b27) b28) b29) b30) b31) b32) b33) b34) b35) b36) b37) b38) b39) b40) b41) b42) b43) b44) b45) b46) b47) b48
  exact Eq.mpr (congrArg (K 0 0 26849 9538) rowsSplit) h
#print axioms allBlocks
end OMA.E107CompactProof
