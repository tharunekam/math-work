import RowGeometry
import IndexedImage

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
