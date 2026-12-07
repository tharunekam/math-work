prelude
import CyclicAnchors

namespace WrapAnchor262144
open Rule30CyclicAnchors

private def data : Array Nat := #[
  0x1, 0xcd9c00000001, 0x581000000001, 0xd2ac00000001, 0xec6000000001, 0x1e3c00000001, 0x52b000000001, 0x88cc00000001,
  0xd38000000001, 0x381c00000001, 0x439000000001, 0x702c00000001, 0x9ce000000001, 0x81bc00000001, 0x2d3000000001, 0xb34c00000001,
  0x3a0000000001, 0xb9c00000001, 0xb21000000001, 0xa0ac00000001, 0xee6000000001, 0x1c3c00000001, 0xf4b000000001, 0xcacc00000001,
  0x218000000001, 0x821c00000001, 0x99000000001, 0x922c00000001, 0x42e000000001, 0xd3bc00000001, 0xdb3000000001, 0x114c00000001,
  0x780000000001, 0x959c00000001, 0x401000000001, 0x3aac00000001, 0x746000000001, 0x263c00000001, 0xfab000000001, 0x10cc00000001,
  0xcb8000000001, 0xc01c00000001, 0x4b9000000001, 0x882c00000001, 0xc4e000000001, 0x29bc00000001, 0x953000000001, 0x4b4c00000001,
  0xc20000000001, 0xd39c00000001, 0xca1000000001, 0x38ac00000001, 0xe66000000001, 0xb43c00000001, 0x5cb000000001, 0x62cc00000001,
  0xc98000000001, 0xba1c00000001, 0xa19000000001, 0x8a2c00000001, 0x2ae000000001, 0xebbc00000001, 0xf33000000001, 0x94c00000001,
  0x1
]

def stored (b : Nat) : Nat := data[b]?.getD 0

def Entry (b : Nat) : Prop :=
  walk 48 4096 (stored b) = stored (b+1) ∧
    (b=0 ∨ rejected 48 24 0 (stored b) = true ∧ rejected 48 24 4 (stored b) = true)

def Rows (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → Entry i

theorem single (i : Nat) (h : Entry i) : Rows i (i+1) := by
  intro b hlo hhi
  have hb : b = i := by omega
  simpa only [hb] using h

theorem join {a b c : Nat} (left : Rows a b) (right : Rows b c) : Rows a c := by
  intro i lo hi
  by_cases h : i < b
  · exact left i lo h
  · exact right i (by omega) hi

end WrapAnchor262144
