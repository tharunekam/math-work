import Integration
namespace Packing35.Rup
private def inputCodes : Table := (.packed 5 0x1ef6f159c400 0x359d0001)
private def learned : Table := (.page 59 0x13b70a6270000a4a75414c4e000180003f2debc0002009d5653134000400000a626080008000000001100010002988c2230004)
private def proofHints : Table := (.fork (.packed 5 0x150000000000 0x1d0001) (.page 21 0x3a0003d0001e8000f40007a0003d0001))

private def denseTags (i : Nat) := checkedTag (inputCodes.get i)
private def denseDb := database denseTags 7 learned
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem range7to14 : scan (validStep denseDb proofHints) 7 7 = true := by decide +kernel

end Packing35.Rup

#print axioms Packing35.Rup.range7to14
