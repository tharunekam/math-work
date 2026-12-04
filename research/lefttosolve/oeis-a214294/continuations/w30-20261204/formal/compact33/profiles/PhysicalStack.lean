import RowGeometry
import IndexedImage
import WeightedLayout

set_option maxHeartbeats 150000


/-! A physical column transition lifts to a certified symbolic frontier inclusion. -/
namespace CapDP.PhysicalImage
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.RowGeometry
open CapDP.RowMachine CapDP.SymbolicImage CapDP.IndexedImage
abbrev Gp := CapDP.GeometryTransfer.Group

def pairBits (x y : Bool) : PairDigit :=
  let h (a b : Bool) : a.toNat + 2*b.toNat < 4 := by cases a <;> cases b <;> decide
  ⟨x.toNat+2*y.toNat,h x y⟩

def carryDigit (s : Boundary) (r : Nat) : PairDigit :=
  pairBits (decide (r∈s.now)) (decide (r∈s.next))

theorem pair_low (x y : Bool) : (pairBits x y).val.testBit 0=x := by cases x <;> cases y <;> decide
theorem pair_high (x y : Bool) : (pairBits x y).val.testBit 1=y := by cases x <;> cases y <;> decide

theorem bool_ext {a b : Bool} (h : (a=true ↔ b=true)) : a=b := by cases a <;> cases b <;> simp_all

theorem group_bit (g : Gp) (r d : Nat) (hd : d<3) :
    (digit g r).val.testBit d = decide (r∈lane g d) := by
  apply bool_ext
  have eq := Finset.ext_iff.mp (digit_exact g r) d
  simpa only [rows,rasterRows,Finset.mem_filter,Finset.mem_range,hd,true_and,decide_eq_true_eq] using eq

private theorem lane_member (g : Gp) (r d : Nat) (hd : d<3) :
    (digit g r).val.testBit d=true ↔ r∈lane g d := by
  rw [group_bit g r d hd,decide_eq_true_eq]

private theorem first_bit (g : Gp) (r : Nat) : (digit g r).val.testBit 0=true ↔ r∈g.first :=
  lane_member g r 0 (by decide)

private theorem middle_bit (g : Gp) (r : Nat) : (digit g r).val.testBit 1=true ↔ r∈g.middle :=
  lane_member g r 1 (by decide)

theorem current_bit (s : Boundary) (g : Gp) (r : Nat) :
    merged (carryDigit s r) (digit g r) = decide (r∈s.now∪g.first) := by
  apply bool_ext
  simp only [merged,carryDigit,pair_low,Bool.or_eq_true,first_bit,decide_eq_true_eq,Finset.mem_union]

theorem next_digit (s : Boundary) (g : Gp) (r : Nat) :
    destDigit (carryDigit s r) (digit g r) = carryDigit (advance s g) r := by
  change pairBits ((carryDigit s r).val.testBit 1 || (digit g r).val.testBit 1)
    ((digit g r).val.testBit 2) = _
  rw [group_bit g r 1 (by decide),group_bit g r 2 (by decide)]
  change pairBits ((pairBits _ _).val.testBit 1 || decide (r∈g.middle)) (decide (r∈g.last)) =
    pairBits (decide (r∈s.next∪g.middle)) (decide (r∈g.last))
  rw [pair_high]
  congr 1
  apply bool_ext
  simp only [Bool.or_eq_true,decide_eq_true_eq,Finset.mem_union]

def rowAt (h : Nat) (target : Rows) (obs : Option Rows) (emptyOnly : Bool) (r : Nat) : RowSpec :=
  ⟨emptyOnly || decide (h≤r),
    if r<h then some (decide (r∈target)) else obs.map (fun exterior => decide (r∈exterior))⟩

def ObservesRows (obs : Option Rows) (actual : Rows) : Prop := obs=none ∨ obs=some actual

theorem allowed_row (h : Nat) (r : Nat) (target : Rows) (obs : Option Rows) (emptyOnly : Bool)
    (s : Boundary) (g : Gp) (fit : Fits (Finset.range h) target s g)
    (observed : ObservesRows obs (emitted (Finset.range h) s g)) :
    Allowed (rowAt h target obs emptyOnly r) (carryDigit s r) (digit g r) := by
  constructor
  · rintro ⟨x,y⟩
    have hx : r ∈ s.now := of_decide_eq_true (by simpa only [carryDigit,pair_low] using x)
    have hy : r ∈ g.first := (first_bit g r).mp y
    exact Finset.disjoint_left.mp fit.1 hx hy
  constructor
  · rintro ⟨x,y⟩
    have hx : r ∈ s.next := of_decide_eq_true (by simpa only [carryDigit,pair_high] using x)
    have hy : r ∈ g.middle := (middle_bit g r).mp y
    exact Finset.disjoint_left.mp fit.2.1 hx hy
  · rw [current_bit]
    by_cases core : r<h
    · right
      change (if r<h then _ else _) = _
      rw [if_pos core]
      congr 1
      apply bool_ext
      rw [decide_eq_true_eq,decide_eq_true_eq,←fit.2.2,Finset.mem_inter]
      exact and_iff_left (Finset.mem_range.mpr core)
    · rcases observed with rfl | rfl
      · left
        simp [rowAt,core]
      · right
        change (if r<h then _ else _) = _
        rw [if_neg core]
        change some (decide (r∈emitted (Finset.range h) s g)) = _
        congr 1
        apply bool_ext
        simp only [decide_eq_true_eq,emitted,Finset.mem_sdiff,Finset.mem_range,core,not_false_eq_true,and_true]

def sample {α : Type} (f : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | n+1, c => f c :: sample f n (c+1)

def layout (h : Nat) (target : Rows) (obs : Option Rows) (emptyOnly : Bool) : List RowSpec :=
  sample (rowAt h target obs emptyOnly) (h+2) 0

def stateWord (h : Nat) (s : Boundary) : List PairDigit := sample (carryDigit s) (h+2) 0

theorem physical_labels (h n c : Nat) (target : Rows) (obs : Option Rows) (emptyOnly : Bool)
    (s : Boundary) (g : Gp) (fit : Fits (Finset.range h) target s g)
    (observed : ObservesRows obs (emitted (Finset.range h) s g)) :
    Labels (sample (rowAt h target obs emptyOnly) n c) (sample (carryDigit s) n c)
      (sample (digit g) n c) (sample (carryDigit (advance s g)) n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih => exact ⟨allowed_row h c target obs emptyOnly s g fit observed,next_digit s g c,ih _⟩

theorem normal_word (h n c : Nat) (target : Rows) (obs : Option Rows) (g : Gp) :
    word (sample (rowAt h target obs false) n c) (sample (digit g) n c) = letters g h n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change (false || decide (h≤c),digit g c) :: _ = (decide (h≤c),digit g c) :: _
    rw [Bool.false_or]
    exact congrArg (List.cons _) (ih (c+1))

theorem empty_digit (r : Nat) : digit emptyGroup r=0 := by
  have emp : rasterRows emptyGroup r=∅ := by
    ext d
    simp [rasterRows,lane,emptyGroup]
  apply Fin.ext
  simp [digit,emp,CapDP.BitTransfer.encode_empty]

theorem empty_word_run (h n c : Nat) (target : Rows) (obs : Option Rows) :
    CapDP.RowMachine.run (word (sample (rowAt h target obs true) n c) (sample (digit emptyGroup) n c)) 1=1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change CapDP.RowMachine.run _ (fastStep (true || decide (h≤c),digit emptyGroup c) 1)=1
    rw [Bool.true_or,empty_digit]
    have edge : fastStep (true,0) 1=1 := by decide
    rw [edge]
    exact ih (c+1)

def modelPool (emptyOnly : Bool) (h : Nat) : List Gp := if emptyOnly then [] else tilesAt h

theorem observed_group_word (h : Nat) (bound : h≤31) (target : Rows) (obs : Option Rows)
    (emptyOnly : Bool) (g : Gp) (hg : g ∈ groups (modelPool emptyOnly h)) :
    accept (word (layout h target obs emptyOnly) (sample (digit g) (h+2) 0))=true := by
  cases emptyOnly with
  | false =>
    rw [layout,normal_word]
    exact group_word_accepted bound hg
  | true =>
    have eq : g=emptyGroup := by simpa [modelPool,groups] using hg
    subst g
    unfold accept layout
    rw [empty_word_run]
    decide

theorem indexed_physical_step (h : Nat) (bound : h≤31) (target : Rows) (obs : Option Rows) (emptyOnly : Bool)
    (child : Children) (dead : ∀ i, child 0 i=0) (contexts : Array Context) (entries : Array Entry)
    (hints : Hints) (pass : allOK child contexts entries hints=true) (ctx idx src dst : Nat)
    (spells : Spells contexts ctx (layout h target obs emptyOnly))
    (root : entries[idx]?=some ⟨ctx,⟨src,dst,0⟩⟩)
    (s : Boundary) (g : Gp) (hg : g∈groups (modelPool emptyOnly h))
    (fit : Fits (Finset.range h) target s g) (observed : ObservesRows obs (emitted (Finset.range h) s g))
    (input : Reads child src (stateWord h s)) :
    Reads child dst (stateWord h (advance s g)) := by
  exact indexed_inclusion child dead contexts entries hints pass _ ctx idx src dst spells root _ _ _
    input (physical_labels h (h+2) 0 target obs emptyOnly s g fit observed)
    (observed_group_word h bound target obs emptyOnly g hg)

inductive Chain (h : Nat) (child : Children) : List Column → List (Option Rows) → Nat → Nat → Prop
  | stop (root : Nat) : Chain h child [] [] root root
  | step {c : Column} {cs : List Column} {o : Option Rows} {os : List (Option Rows)} {src mid dst : Nat}
      (localStep : ∀ (s : Boundary) (g : Gp), g∈groups c.pool → Fits (Finset.range h) c.required s g →
        ObservesRows o (emitted (Finset.range h) s g) → Reads child src (stateWord h s) →
        Reads child mid (stateWord h (advance s g)))
      (rest : Chain h child cs os mid dst) : Chain h child (c::cs) (o::os) src dst

def ObservesTrace : List (Option Rows) → List Rows → Prop
  | [], [] => True
  | o::os, r::rs => ObservesRows o r ∧ ObservesTrace os rs
  | _, _ => False

theorem chain_sound {h : Nat} {child : Children} {cs : List Column} {os : List (Option Rows)}
    {src dst : Nat} (certificate : Chain h child cs os src dst)
    {s finish : Boundary} {trace : List Rows}
    (path : (finish,trace) ∈ evaluate (Finset.range h) cs s) (observed : ObservesTrace os trace)
    (initial : Reads child src (stateWord h s)) : Reads child dst (stateWord h finish) := by
  induction certificate generalizing s finish trace with
  | stop root =>
    have eq : (finish,trace)=(s,[]) := Finset.mem_singleton.mp path
    have term : finish=s := congrArg Prod.fst eq
    simpa only [term] using initial
  | step localStep rest ih =>
    obtain ⟨g,hg,move⟩ := Finset.mem_biUnion.mp path
    obtain ⟨pool,fit⟩ := Finset.mem_filter.mp hg
    obtain ⟨⟨f,tail⟩,nextPath,eq⟩ := Finset.mem_image.mp move
    cases eq
    obtain ⟨here,more⟩ := observed
    exact ih nextPath more (localStep s g pool fit here initial)

theorem dead_root_excludes {h : Nat} {child : Children} (dead : ∀ i, child 0 i=0)
    {cs : List Column} {os : List (Option Rows)} {src : Nat} (certificate : Chain h child cs os src 0)
    {s : Boundary} (initial : Reads child src (stateWord h s)) :
    ¬ ∃ finish trace, (finish,trace) ∈ evaluate (Finset.range h) cs s ∧ ObservesTrace os trace := by
  rintro ⟨f,t,path,obs⟩
  exact dead_rejects child dead _ (chain_sound certificate path obs initial)

end CapDP.PhysicalImage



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



/-! Certified disjoint join of the two upper half-column frontiers. -/
namespace CapDP.WeightedSeam
open CapDP.GeometryTransfer CapDP.RowMachine CapDP.SymbolicImage CapDP.PhysicalImage
open CapDP.WeightedPhysical

def FitsPair (w e : PairDigit) : Prop :=
  ¬ (w.val.testBit 0=true ∧ e.val.testBit 1=true) ∧
  ¬ (w.val.testBit 1=true ∧ e.val.testBit 0=true)
instance (w e : PairDigit) : Decidable (FitsPair w e) := by
  unfold FitsPair
  infer_instance

def vacancy (measured a b : Bool) : Nat := (measured && !(a || b)).toNat

def seamCharge (measured : Bool) (w e : PairDigit) : Nat :=
  vacancy measured (w.val.testBit 0) (e.val.testBit 1) +
    vacancy measured (w.val.testBit 1) (e.val.testBit 0)

inductive SeamPath : List Bool → List PairDigit → List PairDigit → Nat → Prop
  | done : SeamPath [] [] [] 0
  | step {m : Bool} {ms : List Bool} {w e : PairDigit} {ws es : List PairDigit} {n : Nat}
      (clear : FitsPair w e) (tail : SeamPath ms ws es n) :
      SeamPath (m::ms) (w::ws) (e::es) (seamCharge m w e+n)

/-- A negative certificate that two accepted root languages contain no
collision-free pair whose two common columns incur precisely this charge. -/
def excluded (child : Children) : List Bool → Nat → Nat → Nat → Bool
  | [], a, b, rem => decide (a≠1 ∨ b≠1 ∨ rem≠0)
  | m::ms, a, b, rem =>
    if a=0 ∨ b=0 then true else
      (List.finRange 4).all fun w => (List.finRange 4).all fun e =>
        if FitsPair w e ∧ seamCharge m w e≤rem then
          excluded child ms (child a w) (child b e) (rem-seamCharge m w e)
        else true

theorem excludes_path (child : Children) (dead : ∀ i, child 0 i=0)
    {ms : List Bool} {ws es : List PairDigit} {n : Nat} (path : SeamPath ms ws es n)
    {a b : Nat} (check : excluded child ms a b n=true)
    (west : Reads child a ws) (east : Reads child b es) : False := by
  induction path generalizing a b with
  | done =>
    change decide (a≠1 ∨ b≠1 ∨ (0 : Nat)≠0)=true at check
    rcases of_decide_eq_true check with hw | he | hz
    · exact hw west
    · exact he east
    · exact hz rfl
  | @step m ms w e ws es n clear tail ih =>
    by_cases bad : a=0 ∨ b=0
    · rcases bad with rfl|rfl
      · exact dead_rejects child dead _ west
      · exact dead_rejects child dead _ east
    · simp only [excluded,if_neg bad] at check
      have westRow := List.all_eq_true.mp check w (List.mem_finRange w)
      have eastRow := List.all_eq_true.mp westRow e (List.mem_finRange e)
      have allowed : FitsPair w e ∧ seamCharge m w e ≤ seamCharge m w e+n := ⟨clear,by omega⟩
      have rem : seamCharge m w e+n-seamCharge m w e=n := by omega
      simp only [if_pos allowed,rem] at eastRow
      exact ih eastRow west east

theorem physical_pair (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) (r : Nat) :
    FitsPair (carryDigit w r) (carryDigit e r) := by
  simp only [FitsPair,carryDigit,pair_low,pair_high,decide_eq_true_eq]
  exact ⟨fun p => Finset.disjoint_left.mp left p.1 p.2,fun p => Finset.disjoint_left.mp right p.1 p.2⟩

theorem one_vacancy (h r : Nat) (a b : Rows) :
    vacancy (decide (r<h)) (decide (r∈a)) (decide (r∈b)) =
      if r<h ∧ r∉a∪b then 1 else 0 := by
  by_cases measured : r<h <;> by_cases x : r∈a <;> by_cases y : r∈b <;>
    simp [vacancy,measured,x,y]

theorem actual_seam_charge (h r : Nat) (w e : Boundary) :
    seamCharge (decide (r<h)) (carryDigit w r) (carryDigit e r) =
      (if r<h ∧ r∉w.now∪e.next then 1 else 0) +
      (if r<h ∧ r∉w.next∪e.now then 1 else 0) := by
  simp only [seamCharge,carryDigit,pair_low,pair_high,one_vacancy]

theorem sample_path (h n c : Nat) (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) :
    SeamPath (sample (fun r => decide (r<h)) n c)
      (sample (carryDigit w) n c) (sample (carryDigit e) n c)
      ((window h n c (w.now∪e.next)).card + (window h n c (w.next∪e.now)).card) := by
  induction n generalizing c with
  | zero =>
    have empty (s : Rows) : window h 0 c s=∅ := by
      ext r
      simp only [window,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      omega
    rw [empty,empty]
    exact SeamPath.done
  | succ n ih =>
    have total : (window h (n+1) c (w.now∪e.next)).card + (window h (n+1) c (w.next∪e.now)).card =
      seamCharge (decide (c<h)) (carryDigit w c) (carryDigit e c) +
      ((window h n (c+1) (w.now∪e.next)).card + (window h n (c+1) (w.next∪e.now)).card) := by
        rw [window_card,window_card,actual_seam_charge]
        omega
    rw [total]
    exact SeamPath.step (physical_pair _ _ left right c) (ih (c+1))

def seamLayout (h : Nat) := sample (fun r => decide (r<h)) (h+2) 0

def vacancies (h : Nat) (w e : Boundary) : Nat :=
  (Finset.range h \ (w.now∪e.next)).card + (Finset.range h \ (w.next∪e.now)).card

theorem actual_excludes (h : Nat) (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) (child : Children) (dead : ∀ i, child 0 i=0)
    (a b : Nat) (west : Reads child a (stateWord h w)) (east : Reads child b (stateWord h e))
    (certificate : excluded child (seamLayout h) a b (vacancies h w e)=true) : False := by
  have physical := sample_path h (h+2) 0 w e left right
  rw [window_full,window_full] at physical
  exact excludes_path child dead physical certificate west east

end CapDP.WeightedSeam
