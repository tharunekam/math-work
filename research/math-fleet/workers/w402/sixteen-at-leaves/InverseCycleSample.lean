import InverseCycle

namespace W402.GrowthProgram

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem retained_cycle_0 : InverseCycle.verify ⟨20, 0x1480008a0000340008102018080020c0030020030080011100049000205000060800c04000a04040048000a1000418000490000a000014⟩ 0x21db38322e52cc940c40 0xc09b08da6743e50f2100 = true := by
  decide +kernel

#print axioms retained_cycle_0

theorem retained_cycle_1 : InverseCycle.verify ⟨21, 0x409001a0001a00003100000c04024010032080010a0000c10405400018040080c10080801800818001000848012280004500040900028000044⟩ 0x341f3945cd384a920c40 0xcbaed98000407f532160 = true := by
  decide +kernel

#print axioms retained_cycle_1

end W402.GrowthProgram
