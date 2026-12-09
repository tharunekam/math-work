import E19ColorTransport

/-! Soundness of the concrete low-bit mask and color tables used for the Fin 13 leaf. -/
namespace E19MaskTable
open E19Certificate

def largeOK (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  largeMasks.all fun m => (table.map Prod.fst).contains m

def pairsOK (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  (List.range 13).all fun i => (List.range i).all fun j =>
    let edge := 2 ^ i + 2 ^ j
    largeMasks.any (fun m => (m &&& edge) == edge) || (table.map Prod.fst).contains edge

def validOK (limit : ℕ) (table : List (ℕ × ℕ)) : Bool :=
  table.all fun a => decide (a.2 < limit) && table.all fun b =>
    a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0

def tableOK (limit : ℕ) (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  largeOK largeMasks table && pairsOK largeMasks table && validOK limit table

def canon (largeMasks : List ℕ) : Family := (largeMasks.map decode).toFinset

private def entry (t : ℕ × ℕ) : ℕ × Fin 13 := (t.1,⟨t.2 % 13,Nat.mod_lt _ (by decide)⟩)

private theorem decode_and (m n : ℕ) : decode (m &&& n) = decode m ∩ decode n := by
  ext v
  simp [decode,Nat.testBit_and]

private theorem decode_pair (i j : Point) (ij : i < j) :
    decode (2^j.val + 2^i.val) = {i,j} := by
  have allPairs : ∀ a b : Fin 13, a < b → decode (2^b.val + 2^a.val) = {a,b} := by decide +kernel
  exact allPairs i j ij

theorem table_sound (limit : ℕ) (cap : limit ≤ 13) (masks : List ℕ) (table : List (ℕ × ℕ))
    (checked : tableOK limit masks table = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = canon masks)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have good : largeOK masks table = true ∧ pairsOK masks table = true ∧
      validOK limit table = true := by
    simpa only [tableOK,Bool.and_eq_true,and_assoc] using checked
  let rows := (table.map entry).toFinset
  have lookup (m : ℕ) (hm : m ∈ table.map Prod.fst) : ∃ t ∈ rows, decode t.1 = decode m := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨entry t,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩),rfl⟩
  have fact (a : ℕ × ℕ) (ha : a ∈ table) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good.2.2 a ha)
  apply color_of_table e form minimum linear rows
  · apply cover_completion
    · intro b hb
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact lookup _ (List.contains_iff_mem.mp (List.all_eq_true.mp good.1 m hm))
    · intro i j ij free
      let edge := 2^j.val + 2^i.val
      have pair := List.all_eq_true.mp (List.all_eq_true.mp good.2.1 j.val
        (List.mem_range.mpr j.isLt)) i.val (List.mem_range.mpr ij)
      rcases Bool.or_eq_true_iff.mp pair with inside | used
      · obtain ⟨m,hm,hme⟩ := List.any_eq_true.mp inside
        have me : m &&& edge = edge := beq_iff_eq.mp hme
        have inclusion := decode_and m edge
        rw [me] at inclusion
        have largeLine : decode m ∈ canon masks :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
        apply False.elim (free (decode m) largeLine ?_)
        rw [←decode_pair i j ij]
        intro v hv
        exact (Finset.mem_inter.mp (inclusion ▸ hv)).1
      · obtain ⟨t,ht,eq⟩ := lookup edge (List.contains_iff_mem.mp used)
        exact ⟨t,ht,eq.trans (decode_pair i j ij)⟩
  · intro t ht u hu same different
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have lowA : a.2 < 13 := (of_decide_eq_true (fact a ha).1).trans_le cap
    have lowB : b.2 < 13 := (of_decide_eq_true (fact b hb).1).trans_le cap
    have rawEq := congrArg Fin.val same
    change a.2 % 13 = b.2 % 13 at rawEq
    rw [Nat.mod_eq_of_lt lowA,Nat.mod_eq_of_lt lowB] at rawEq
    have neq : a.1 ≠ b.1 := different
    have ok := List.all_eq_true.mp (fact a ha).2 b hb
    have zero : a.1 &&& b.1 = 0 := by
      simpa [neq,rawEq] using ok
    have dis := decode_and a.1 b.1
    rw [zero] at dis
    have empty : decode 0 = ∅ := by ext v; simp [decode]
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have mem : v ∈ decode a.1 ∩ decode b.1 := Finset.mem_inter.mpr ⟨hva,hvb⟩
    rw [←dis,empty] at mem
    exact Finset.notMem_empty v mem

end E19MaskTable

#print axioms E19MaskTable.table_sound
