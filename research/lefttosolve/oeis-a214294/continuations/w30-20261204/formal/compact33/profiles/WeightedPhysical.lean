import PhysicalImage
import WeightedLayout

/-! Connect the charged WCF half-column transfer to actual uncovered lattice cells. -/
namespace CapDP.WeightedPhysical
open CapDP.GeometryTransfer CapDP.RowMachine CapDP.RowGeometry CapDP.SymbolicImage
open CapDP.PhysicalImage CapDP.WeightedImage

def freeRow (h r : Nat) : RowSpec := ⟨decide (h≤r),none⟩

theorem freeLayoutFrom_eq (h n c : Nat) :
    freeLayoutFrom h n c = sample (freeRow h) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

def window (h n c : Nat) (occupied : Rows) : Rows :=
  (Finset.range h).filter (fun r => c≤r ∧ r<c+n ∧ r∉occupied)

theorem window_succ (h n c : Nat) (occupied : Rows) :
    window h (n+1) c occupied =
      if c<h ∧ c∉occupied then insert c (window h n (c+1) occupied)
      else window h n (c+1) occupied := by
  split <;> ext r <;>
    simp only [window,Finset.mem_filter,Finset.mem_range,Finset.mem_insert] <;> grind

theorem window_card (h n c : Nat) (occupied : Rows) :
    (window h (n+1) c occupied).card =
      (if c<h ∧ c∉occupied then 1 else 0) + (window h n (c+1) occupied).card := by
  have outside : c∉window h n (c+1) occupied := by
    intro mem
    have bound := (Finset.mem_filter.mp mem).2.1
    omega
  rw [window_succ]
  split <;> simp_all [Nat.add_comm]

theorem window_full (h : Nat) (occupied : Rows) :
    window h (h+2) 0 occupied = Finset.range h \ occupied := by
  ext r
  simp only [window,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range]
  grind

theorem actual_charge (h r : Nat) (s : Boundary) (g : Gp) :
    charge (freeRow h r) (carryDigit s r) (digit g r) =
      if r<h ∧ r∉s.now∪g.first then 1 else 0 := by
  unfold charge
  rw [current_bit]
  by_cases inside : r<h
  · have ordinary : ¬ h≤r := by omega
    by_cases covered : r∈s.now∪g.first <;> simp [freeRow,ordinary,inside,covered]
  · have flush : h≤r := by omega
    simp [freeRow,flush,inside]

theorem sample_cost (h n c : Nat) (s : Boundary) (g : Gp) :
    cost (sample (freeRow h) n c) (sample (carryDigit s) n c) (sample (digit g) n c) =
      (window h n c (s.now∪g.first)).card := by
  induction n generalizing c with
  | zero =>
    have empty : window h 0 c (s.now∪g.first)=∅ := by
      ext r
      simp only [window,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      omega
    rw [empty]
    rfl
  | succ n ih =>
    change charge (freeRow h c) (carryDigit s c) (digit g c) +
      cost (sample (freeRow h) n (c+1)) (sample (carryDigit s) n (c+1))
        (sample (digit g) n (c+1)) = _
    rw [actual_charge,ih,window_card]

theorem exact_column_cost (h : Nat) (s : Boundary) (g : Gp) :
    cost (freeLayout h) (stateWord h s) (sample (digit g) (h+2) 0) =
      (Finset.range h \ (s.now∪g.first)).card := by
  rw [freeLayout,freeLayoutFrom_eq,stateWord,sample_cost,window_full]

theorem free_labels (h n c : Nat) (s : Boundary) (g : Gp)
    (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle) :
    Labels (sample (freeRow h) n c) (sample (carryDigit s) n c)
      (sample (digit g) n c) (sample (carryDigit (advance s g)) n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    have old := allowed_row h c ((s.now∪g.first)∩Finset.range h) none false s g
      ⟨lo,hi,rfl⟩ (Or.inl rfl)
    exact ⟨⟨old.1,old.2.1,Or.inl rfl⟩,next_digit s g c,ih (c+1)⟩

theorem free_word (h n c : Nat) (g : Gp) :
    word (sample (freeRow h) n c) (sample (digit g) n c)=letters g h n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

theorem actual_path (h : Nat) (bound : h≤31) (s : Boundary) (g : Gp)
    (hg : g∈groups (tilesAt h)) (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle) :
    ImagePath (freeLayout h) 0 (stateWord h s) (sample (digit g) (h+2) 0)
      (stateWord h (advance s g)) := by
  rw [freeLayout,freeLayoutFrom_eq]
  apply (image_characterization ..).mpr
  refine ⟨free_labels h (h+2) 0 s g lo hi,?_⟩
  rw [free_word]
  have accepted := group_word_accepted bound hg
  exact (walk_iff_physical ..).mpr
    ((physicalWalk_iff_evaluate ..).mpr ((accept_iff_geometric_path ..).mp accepted))

theorem actual_direct (h : Nat) (bound : h≤31) (s : Boundary) (g : Gp)
    (hg : g∈groups (tilesAt h)) (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle)
    (child : Children) (dead : ∀ i, child 0 i=0) (src dst : Nat)
    (checked : direct child (freeLayout h) ⟨src,dst,0⟩ (Finset.range h \ (s.now∪g.first)).card=true)
    (readable : Reads child src (stateWord h s)) : Reads child dst (stateWord h (advance s g)) :=
  direct_path child dead (actual_path h bound s g hg lo hi) checked
    (exact_column_cost h s g).symm readable

theorem actual_indexed (h : Nat) (bound : h≤31) (s : Boundary) (g : Gp)
    (hg : g∈groups (tilesAt h)) (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle)
    (child : Children) (dead : ∀ i, child 0 i=0) (contexts : Array CapDP.IndexedImage.Context)
    (work : Array Work) (hints : CapDP.IndexedImage.Hints)
    (pass : ∀ i<work.size, checkedAt child contexts work hints i=true)
    (ctx idx src dst : Nat) (spelling : CapDP.IndexedImage.Spells contexts ctx (freeLayout h))
    (root : work[idx]?=some ⟨ctx,(Finset.range h \ (s.now∪g.first)).card,⟨src,dst,0⟩⟩)
    (readable : Reads child src (stateWord h s)) : Reads child dst (stateWord h (advance s g)) :=
  indexed_path child dead contexts work hints pass (actual_path h bound s g hg lo hi) spelling root
    (exact_column_cost h s g).symm readable

end CapDP.WeightedPhysical
