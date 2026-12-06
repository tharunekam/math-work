import W51WallExtremalTree

/-! The complete finite preimage tree through height four, keyed by
the chronological boundary word at each height. The raw forward
certificate is independent of the large width-60 upper bound. -/
namespace W51.WallExtremalLevels

open W51.WallExtremalTree W51.ForcedHalf W51.ForcedPacked W51.WallPreimages W51.SevenHistory

def node (h a : Nat) : Nat :=
  ([[0xdf8f19b8f2342843],
    [0x64e9d0ce9c17af7a,0x64e9d0ce9c17af81],
    [0x372e6072e7d4a94c,0x372e6072e7d4a94b,0x372e6072e7d4c4fe,0x372e6072e7d4c4fd],
    [0x19c43f9c4256ad68,0x19c43f9c4256ad87,0x19c43f9c4256ad6a,0x19c43f9c4256ad71,0x19c43f9c42587724,0x19c43f9c42587693,0x19c43f9c42587726,0x19c43f9c42587725],
    [0xe77a4e77b62c630,0xe77a4e77b62c62f,0xe77a4e77b62c502,0xe77a4e77b62a8f9,0xe77a4e77b62c62c,0xe77a4e77b62c62b,0xe77a4e77b62c59e,0xe77a4e77b62c59d,0xe77a4e77b8f99b8,0xe77a4e77b8f99b7,0xe77a4e77b5022da,0xe77a4e77b5022e1,0xe77a4e77b8f99b4,0xe77a4e77b8f99c3,0xe77a4e77b8f99b6,0xe77a4e77b8f99b5]].getD h []).getD a 0

set_option maxRecDepth 16000 in
theorem table : ∀ h : Fin 5, ∀ a : Fin 16, a.val<2^h.val →
    rows (fun _ => false) (node h.val a.val) h.val=top ∧
    ∀ t : Fin 4, t.val<h.val →
      cells (fun _ => false) (node h.val a.val) t.val 0=a.val.testBit t.val := by decide +kernel

set_option maxRecDepth 16000 in
theorem distinct_nodes : ∀ h : Fin 5, ∀ a b : Fin 16,
    a.val<2^h.val → b.val<2^h.val → node h.val a.val=node h.val b.val → a=b := by decide +kernel

/-- Every spatial predecessor at each of the five indicated levels
is the member selected by its boundary observations, even if infinite
spatial support is initially allowed. -/
theorem classify (h : Fin 5) {X} (ex : Evolves (fun _ => false) X)
    (last : ∀ j, X h.val j=top.testBit j) :
    ∃ a : Fin (2^h.val), ∀ j, X 0 j=(node h.val a.val).testBit j := by
  let q := pack (fun t => X t 0) h.val 0
  have size : q<2^h.val := packed_bound _ _ _
  have cap : 2^h.val≤16 := Nat.pow_le_pow_right Nat.zero_lt_two (show h.val≤4 by have hh := h.isLt; omega)
  let a : Fin 16 := ⟨q,by omega⟩
  refine ⟨⟨q,size⟩,?_⟩
  apply rewind ex (physical (fun _ => false) (node h.val q)) h.val 0
  · intro t ht
    have small : t<4 := by have hi := h.isLt; omega
    have e := (table h a size).2 ⟨t,small⟩ ht
    have bit := packed_value (fun t => X t 0) h.val 0 t ht
    change q.testBit t=X (0+t) 0 at bit
    simpa only [Nat.zero_add] using bit.symm.trans e.symm
  · intro j
    change X (0+h.val) j=(rows (fun _ => false) (node h.val q) (0+h.val)).testBit j
    rw [Nat.zero_add,(table h a size).1,last j]

#print axioms table
#print axioms distinct_nodes
#print axioms classify
end W51.WallExtremalLevels
