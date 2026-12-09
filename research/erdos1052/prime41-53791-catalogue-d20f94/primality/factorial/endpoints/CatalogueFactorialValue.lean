import CatalogueFactorialInterval00
import CatalogueFactorialInterval01
import CatalogueFactorialInterval02
import CatalogueFactorialInterval03
import CatalogueFactorialFastData04
import CatalogueFactorialFastData05
import CatalogueFactorialFastData06
import CatalogueFactorialFastData07
import CatalogueFactorialFastData08
import CatalogueFactorialFastData09
import CatalogueFactorialFastData10
import CatalogueFactorialFastData11
import CatalogueFactorialFastData12
import CatalogueFactorialFastData13
import CatalogueFactorialFastData14
import CatalogueFactorialFastData15
import CatalogueFactorialFastData16
import CatalogueFactorialFastData17
import CatalogueFactorialFastData18
import CatalogueFactorialFastData19
import CatalogueFactorialFastData20
import CatalogueFactorialFastData21
import CatalogueFactorialFastData22
import CatalogueFactorialFastData23
import CatalogueFactorialFastData24
import CatalogueFactorialFastData25
import CatalogueFactorialFastData26
import CatalogueFactorialFastData27
import CatalogueFactorialFastData28
import CatalogueFactorialFastData29
import CatalogueFactorialFastTransfer

namespace Erdos1052.Catalogue53791.Factorial

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem factorial_residue : fac 974060 % modulus = residue := by
  have hbase : fac 0 % modulus = 1 := by decide +kernel
  have h00 := step_00 hbase
  have h01 := step_01 h00
  have h02 := step_02 h01
  have h03 := step_03 h02
  have h04 := Fast.step_04 (P := fun a r => fac a % modulus = r) fast_rule h03
  have h05 := Fast.step_05 (P := fun a r => fac a % modulus = r) fast_rule h04
  have h06 := Fast.step_06 (P := fun a r => fac a % modulus = r) fast_rule h05
  have h07 := Fast.step_07 (P := fun a r => fac a % modulus = r) fast_rule h06
  have h08 := Fast.step_08 (P := fun a r => fac a % modulus = r) fast_rule h07
  have h09 := Fast.step_09 (P := fun a r => fac a % modulus = r) fast_rule h08
  have h10 := Fast.step_10 (P := fun a r => fac a % modulus = r) fast_rule h09
  have h11 := Fast.step_11 (P := fun a r => fac a % modulus = r) fast_rule h10
  have h12 := Fast.step_12 (P := fun a r => fac a % modulus = r) fast_rule h11
  have h13 := Fast.step_13 (P := fun a r => fac a % modulus = r) fast_rule h12
  have h14 := Fast.step_14 (P := fun a r => fac a % modulus = r) fast_rule h13
  have h15 := Fast.step_15 (P := fun a r => fac a % modulus = r) fast_rule h14
  have h16 := Fast.step_16 (P := fun a r => fac a % modulus = r) fast_rule h15
  have h17 := Fast.step_17 (P := fun a r => fac a % modulus = r) fast_rule h16
  have h18 := Fast.step_18 (P := fun a r => fac a % modulus = r) fast_rule h17
  have h19 := Fast.step_19 (P := fun a r => fac a % modulus = r) fast_rule h18
  have h20 := Fast.step_20 (P := fun a r => fac a % modulus = r) fast_rule h19
  have h21 := Fast.step_21 (P := fun a r => fac a % modulus = r) fast_rule h20
  have h22 := Fast.step_22 (P := fun a r => fac a % modulus = r) fast_rule h21
  have h23 := Fast.step_23 (P := fun a r => fac a % modulus = r) fast_rule h22
  have h24 := Fast.step_24 (P := fun a r => fac a % modulus = r) fast_rule h23
  have h25 := Fast.step_25 (P := fun a r => fac a % modulus = r) fast_rule h24
  have h26 := Fast.step_26 (P := fun a r => fac a % modulus = r) fast_rule h25
  have h27 := Fast.step_27 (P := fun a r => fac a % modulus = r) fast_rule h26
  have h28 := Fast.step_28 (P := fun a r => fac a % modulus = r) fast_rule h27
  have h29 := Fast.step_29 (P := fun a r => fac a % modulus = r) fast_rule h28
  exact h29

#print axioms factorial_residue

end Erdos1052.Catalogue53791.Factorial
