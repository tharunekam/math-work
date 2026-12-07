module
prelude
public import SharpGapBound
public import Init.Data.Int.OfNat
public import Init.Grind

@[expose] public section
namespace Erdos41.GapDictionaryBudget
open PositiveGapWord

/-- Every pair on an increasing source, recorded by its upper and lower site. -/
def pairs : List Nat → List Edge
  | [] => []
  | x::xs => xs.map (fun y => (y,x)) ++ pairs xs

theorem pair_count (xs : List Nat) :
    2*(pairs xs).length+xs.length=xs.length^2 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [pairs,List.length_append,List.length_map,List.length_cons]
    grind

private theorem pair_support (xs : List Nat) (inc : xs.Pairwise (·<·)) :
    ∀e∈pairs xs,e.1∈xs ∧ e.2∈xs ∧ e.2<e.1 := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp inc
    intro e he
    rcases List.mem_append.mp he with left|right
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp left
      exact ⟨List.mem_cons_of_mem _ hy,List.Mem.head _,first y hy⟩
    · obtain ⟨u,v,lt⟩ := ih sorted e right
      exact ⟨List.mem_cons_of_mem _ u,List.mem_cons_of_mem _ v,lt⟩

private theorem pair_nd (xs : List Nat) (inc : xs.Pairwise (·<·)) : (pairs xs).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp inc
    apply List.nodup_append.mpr
    constructor
    · apply List.pairwise_map.mpr
      exact sorted.imp (fun h eq => (Nat.ne_of_lt h) (congrArg Prod.fst eq))
    · refine ⟨ih sorted,?_⟩
      intro r hr s hs equal
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
      have inTail := (pair_support xs sorted s hs).2.1
      have lt := first s.2 inTail
      have same := congrArg Prod.snd equal
      change x=s.2 at same
      omega

private theorem sum_sizes (shifts : List Int) (block : Int → List Edge) (n : Nat)
    (cap : ∀s∈shifts,3*(block s).length≤4*n) :
    3*(shifts.flatMap block).length≤4*n*shifts.length := by
  induction shifts with
  | nil => simp
  | cons s ss ih =>
    have atS := cap s (List.mem_cons_self)
    have rest := ih (fun t ht => cap t (List.mem_cons_of_mem s ht))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- Copy offsets may vary between source gaps, and exceptions may be arbitrary.
The number of distinct available offsets is charged only once per offset. -/
theorem bound {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (sites : List Nat) (inc : sites.Pairwise (·<·)) (good : ∀x∈sites,P x)
    (shifts : List Int) (nz : ∀s∈shifts,s≠0) (exceptions : List Edge)
    (covers : ∀e∈pairs sites,e∈exceptions ∨
      ∃s∈shifts,Occurs P ((e.1:Int)-e.2+s)) :
    3*sites.length^2 ≤ 3*sites.length+8*sites.length*shifts.length+6*exceptions.length := by
  classical
  let es := pairs sites
  let block (s : Int) := es.filter fun e => decide (Occurs P ((e.1:Int)-e.2+s))
  have core := pair_nd sites inc
  have support := pair_support sites inc
  have cap (s : Int) (hs : s∈shifts) : 3*(block s).length≤4*sites.length := by
    have sub : (block s).Sublist es := List.filter_sublist
    apply SharpGapBound.bound hP (block s) sites (core.sublist sub) s (nz s hs)
    · intro e he
      have m := support e (sub.subset he)
      exact ⟨m.1,m.2.1⟩
    · intro e he
      have m := support e (sub.subset he)
      exact ⟨good _ m.1,good _ m.2.1,m.2.2⟩
    · intro e he
      exact of_decide_eq_true (List.mem_filter.mp he).2
  have sub : es⊆exceptions++shifts.flatMap block := by
    intro e he
    rcases covers e he with err|⟨s,hs,ok⟩
    · exact List.mem_append_left _ err
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,List.mem_filter.mpr ⟨he,decide_eq_true ok⟩⟩)
  have total := core.length_le_of_subset sub
  rw [List.length_append] at total
  have b := sum_sizes shifts block sites.length cap
  have c := pair_count sites
  change 2*es.length+sites.length=sites.length^2 at c
  change es.length≤_ at total
  have conv : 8*sites.length*shifts.length=2*(4*sites.length*shifts.length) := by grind
  omega

end Erdos41.GapDictionaryBudget
#print axioms Erdos41.GapDictionaryBudget.pair_count
#print axioms Erdos41.GapDictionaryBudget.bound
