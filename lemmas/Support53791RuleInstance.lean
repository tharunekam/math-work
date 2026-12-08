import Support53791Supplier
import Support53791RuleData

namespace Erdos1052.Support53791.Instance

def supplierData : SupplierData where
  size := 305
  base := base
  initial := initial
  blocked := blocked
  impossible := impossible
  arm := arm
  absent := absent
  reserved := reserved
  direct := direct
  need := need
  ban := ban
  down := down
  rivalDown := rivalDown
  kidIdx := kidIdx
  forceIdx := forceIdx
  downIdx := downIdx
  baseIdx := baseIdx
  rivalWitnesses := rivalWitnesses
  impossibleWitnesses := impossibleWitnesses

theorem tableEnds (i : Nat) (hi : 305 ≤ i) : need i = 0 ∧ ban i = 0 ∧ down i = 0 := by
  have hn : needRows.size = 305 := by decide +kernel
  have hb : banRows.size = 305 := by decide +kernel
  have hd : downRows.size = 305 := by decide +kernel
  have hn' := @Array.getElem?_eq_none Nat i needRows (hn ▸ hi)
  have hb' := @Array.getElem?_eq_none Nat i banRows (hb ▸ hi)
  have hd' := @Array.getElem?_eq_none Nat i downRows (hd ▸ hi)
  simp only [need, ban, down, hn', hb', hd', Option.getD_none, and_self]


end Erdos1052.Support53791.Instance
