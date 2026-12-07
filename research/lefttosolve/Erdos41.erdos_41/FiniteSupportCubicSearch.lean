module
prelude
public import FrontierInsertionIff
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.FiniteSupportCubicSearch

def Fits : Nat → List Nat → Prop
  | _,[] => True
  | k,x::s => x≤(k+1)^3 ∧ Fits (k+1) s

def active (row pool : List Nat) : List Nat :=
  let t := FrontierBitset.old3 row
  let u := FrontierBitset.rightShiftUnion t row
  let v := FrontierBitset.rightShiftUnion u row
  pool.filter (fun x => !(v.testBit x || u.testBit (2*x) || t.testBit (3*x)))

theorem visible {P : Nat → Prop} (uniq : PrefixTransplant.B3 P) (row pool : List Nat)
    (inside : ∀x∈row,P x) (x : Nat) (h : x∈pool) (fresh : x∉row) (known : P x) :
    x∈active row pool := by
  have one (e : (FrontierBitset.blocked row).testBit x=true) :=
    (FrontierBitset.blocked_excludes uniq row inside x fresh e) known
  have two (e : (FrontierExactBitset.twiceMask row).testBit (2*x)=true) :=
    (FrontierExactBitset.twice_excludes uniq row inside x fresh e) known
  have three (e : (FrontierBitset.old3 row).testBit (3*x)=true) :=
    (FrontierInsertionIff.three_excludes uniq row inside x fresh e) known
  apply List.mem_filter.mpr
  refine ⟨h,?_⟩
  change (!((FrontierBitset.blocked row).testBit x ||
    (FrontierExactBitset.twiceMask row).testBit (2*x) || (FrontierBitset.old3 row).testBit (3*x)))=true
  cases a : (FrontierBitset.blocked row).testBit x <;>
    cases b : (FrontierExactBitset.twiceMask row).testBit (2*x) <;>
    cases c : (FrontierBitset.old3 row).testBit (3*x) <;> simp_all

def search : Nat → List Nat → List Nat → List (List Nat)
  | 0,row,_ => [row.reverse]
  | k+1,row,pool =>
    let options := active row pool
    if options.length<k+1 then [] else
      options.flatMap (fun x => if x≤(row.length+1)^3 then
        search k (x::row) (options.filter (fun y => decide (x<y))) else [])

theorem complete {P : Nat → Prop} (uniq : PrefixTransplant.B3 P) (ys row pool : List Nat)
    (old : ∀x∈row,P x) (points : ∀x∈ys,P x) (free : ∀x∈ys,x∉row)
    (subset : ∀x∈ys,x∈pool) (inc : ys.Pairwise (· < ·)) (fits : Fits row.length ys) :
    row.reverse++ys ∈ search ys.length row pool := by
  induction ys generalizing row pool with
  | nil => simp [search]
  | cons x xs ih =>
    have options y (hy : y∈x::xs) :=
      visible uniq row pool old y (subset y hy) (free y hy) (points y hy)
    have nx := options x List.mem_cons_self
    have nd : (x::xs).Nodup := inc.imp (fun h => Nat.ne_of_lt h)
    have room := nd.length_le_of_subset options
    have enough : ¬(active row pool).length<xs.length+1 := by simp only [List.length_cons] at room; omega
    obtain ⟨after,up⟩ := List.pairwise_cons.mp inc
    have tail y (hy : y∈xs) := List.mem_cons_of_mem x hy
    have old' : ∀y∈x::row,P y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact points _ List.mem_cons_self
      · exact old y h
    have free' : ∀y∈xs,y∉x::row := by
      intro y hy conflict
      rcases List.mem_cons.mp conflict with eq|h
      · have order := after y hy
        omega
      · exact free y (tail y hy) h
    have sub' : ∀y∈xs,y∈(active row pool).filter (fun y => decide (x<y)) := by
      intro y hy
      exact List.mem_filter.mpr ⟨options y (tail y hy),decide_eq_true (after y hy)⟩
    have result := ih (x::row) _ old' (fun y hy => points y (tail y hy))
      free' sub' up fits.2
    rw [List.length_cons,search,if_neg enough]
    apply List.mem_flatMap.mpr
    refine ⟨x,nx,?_⟩
    rw [if_pos fits.1]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using result

end Erdos41.FiniteSupportCubicSearch
#print axioms Erdos41.FiniteSupportCubicSearch.visible
#print axioms Erdos41.FiniteSupportCubicSearch.complete
