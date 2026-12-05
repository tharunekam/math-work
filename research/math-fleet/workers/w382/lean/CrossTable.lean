import CrossRows
namespace Erdos142Interval90.CrossRows
open CatalogueCNF FourTermInterval.Extrema

abbrev Row := Nat × List Step

def good (col : Nat → Nat) (n : Nat) (r : Row) : Bool :=
  unionRows r.1 col r.2 == 2^n-1

/-- The selector recovered from the t-th vertical bit of the column array. -/
def recovered (col : Nat → Nat) (t : Nat) := mask (fun j => (col j).testBit t) 0 45

theorem selected_odd {col : Nat → Nat} {t : Nat} {o : Nat → Bool}
    (selected : Contains o 45 (recovered col t)) : ∀ j < 45, (col j).testBit t = true → o j = true := by
  intro j hj hit
  apply selected j hj
  simpa only [recovered, mask_testBit _ _ _ _ hj, Nat.zero_add] using hit

theorem excludes_row {col : Nat → Nat} {n : Nat} {rows : List Row}
    (ok : rows.all (good col n) = true) {e o : Nat → Bool} (mix : Mixed e o 45)
    {m : Nat} (listed : m ∈ rows.map Prod.fst) (even : Contains e 45 m)
    {t : Nat} (idx : t < n) (odd : Contains o 45 (recovered col t)) : False := by
  obtain ⟨⟨m',steps⟩,member,eq⟩ := List.mem_map.mp listed
  dsimp at eq
  subst m
  have checked := List.all_eq_true.mp ok _ member
  exact no_pair mix even idx (selected_odd odd) steps (beq_iff_eq.mp checked)

/-- A list of explicit masks agrees, position by position, with a consecutive portion
of the bit-transposed table. -/
def transposed (col : Nat → Nat) (offset : Nat) (rows : List Row) : Bool :=
  (List.range rows.length).all (fun i => (rows[i]!).1 == recovered col (offset+i))

def GroupValid (col : Nat → Nat) (n : Nat) (rows : List Row) : Prop :=
  rows.all (good col n) = true ∧
    ∀ m ∈ rows.map Prod.fst, ∃ t < n, recovered col t = m

theorem checked_group {col : Nat → Nat} {n offset : Nat} {rows : List Row}
    (ok : rows.all (good col n) = true) (bounds : offset+rows.length ≤ n)
    (same : transposed col offset rows = true) : GroupValid col n rows := by
  refine ⟨ok,?_⟩
  intro m member
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp member
  obtain ⟨i,hi,hit⟩ := List.getElem_of_mem mem
  have trans := List.all_eq_true.mp same i (List.mem_range.mpr hi)
  have identifies : (rows[i]!).1 = recovered col (offset+i) := beq_iff_eq.mp trans
  have identifies' : r.1 = recovered col (offset+i) := by
    simpa only [getElem!_pos, hi, hit] using identifies
  exact ⟨offset+i,by omega,identifies'.symm.trans eq⟩

def supports (groups : List (List Row)) : List Nat :=
  groups.flatMap (fun g => g.map Prod.fst)

theorem catalogue_exclusion {col : Nat → Nat} {n : Nat} {groups : List (List Row)}
    (checked : ∀ g ∈ groups, GroupValid col n g) {e o : Nat → Bool} (mix : Mixed e o 45)
    {m w : Nat} (hm : m ∈ supports groups) (hw : w ∈ supports groups)
    (even : Contains e 45 m) (odd : Contains o 45 w) : False := by
  obtain ⟨g,gm,mem⟩ := List.mem_flatMap.mp hm
  obtain ⟨h,hmemb,word⟩ := List.mem_flatMap.mp hw
  obtain ⟨t,idx,rfl⟩ := (checked h hmemb).2 w word
  exact excludes_row (checked g gm).1 mix mem even idx odd

#print axioms checked_group
#print axioms catalogue_exclusion
#print axioms excludes_row
end Erdos142Interval90.CrossRows
