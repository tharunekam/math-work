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
  rw [rowsSplit]
  exact join b0 (join b1 (join b2 (join b3 (join b4 (join b5 (join b6 (join b7 (join b8 (join b9 (join b10 (join b11 (join b12 (join b13 (join b14 (join b15 (join b16 (join b17 (join b18 (join b19 (join b20 (join b21 (join b22 (join b23 (join b24 (join b25 (join b26 (join b27 (join b28 (join b29 (join b30 (join b31 (join b32 (join b33 (join b34 (join b35 (join b36 (join b37 (join b38 (join b39 (join b40 (join b41 (join b42 (join b43 (join b44 (join b45 (join b46 (join b47 (b48))))))))))))))))))))))))))))))))))))))))))))))))
theorem packedRows_eq :
    (List.range 9538).map packedClause = selectedBase.toList := by
  rw [List.range_eq_range']
  change P 0 9538 = selectedBase.toList
  calc
    P 0 9538 = S 0 rows := allBlocks.2
    _ = selectedBase.toList := by
      simp only [S, selectedBase, E107VerifiedSelection.select, base,
        List.toList_toArray, E107VerifiedSelection.chooseFrom_map]

#print axioms packedRows_eq
end OMA.E107CompactProof
