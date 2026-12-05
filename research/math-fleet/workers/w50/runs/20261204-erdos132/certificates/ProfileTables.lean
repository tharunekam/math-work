module
public import ProfileRules
public section
namespace Erdos132.Coverage.ProfileTables
open Erdos132.Coverage Erdos132.Coverage.ProfileMask Erdos132.Coverage.ProfileRules

/-- The list element has an actual index in the stated finite domain. -/
@[expose] def positiveMask {n : Nat} (xs : List (Fin n)) : Nat :=
  unionMask (fun p : Fin n => 2^p.val) xs

theorem mem_of_positive {n : Nat} (xs : List (Fin n)) (x : Fin n)
    (h : (positiveMask xs).testBit x.val = true) : x ∈ xs := by
  obtain ⟨p,hmem,hbit⟩ := hit_of_union (fun p : Fin n => 2^p.val) xs x.val h
  have heq : p = x := by
    apply Fin.ext
    exact of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using hbit)
  simpa only [heq] using hmem

/-- A materialized table of feature columns is checked at all 24 coordinates. -/
@[expose] def checkColumns (n : Nat) (profiles : Nat → Nat) (cols : Feature → Nat) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 4).all fun c =>
    decide (cols ⟨i,c⟩ = column profiles n ⟨i,c⟩)

theorem columns_eq {n : Nat} {profiles : Nat → Nat} {cols : Feature → Nat}
    (h : checkColumns n profiles cols = true) : cols = column profiles n := by
  funext f
  obtain ⟨i,c⟩ := f
  have row := (List.all_eq_true.mp h) i (by simp)
  exact of_decide_eq_true ((List.all_eq_true.mp row) c (by simp))

@[expose] def singleWith (n : Nat) (cols : Feature → Nat) (r : Single) : Nat :=
  support n cols (ProfileGraph.features r.req)

@[expose] def pairWith (n : Nat) (cols : Feature → Nat) (r : Pair) : Rectangle :=
  ⟨support n cols (ProfileGraph.features r.leftReq),
   support n cols (ProfileGraph.features r.rightReq),r.shade,r.word⟩

theorem single_table (n parent : Nat) (profiles : Nat → Nat) (excluded : Catalogue.Id → Bool)
    (rules : List Single) (valid : rules.all (checkSingle parent excluded) = true)
    (cols : Feature → Nat) (hcols : cols = column profiles n) (listed : List (Fin n))
    (allBits : positiveMask listed ||| unionMask (singleWith n cols) rules = 2^n-1) (x : Fin n) :
    x ∈ listed ∨ ∃ w, excluded (modelId w) = true ∧
      ProfileGraph.FullValid (t:=1) (by decide) (Catalogue.sites (modelId w)) parent
        (Catalogue.codes (modelId w)) w (fun _ a => digit (profiles x.val) a.val) (fun _ _ => 0) := by
  subst cols
  rcases single_sound n parent _ profiles excluded rules valid allBits x with keep | forbid
  · exact Or.inl (mem_of_positive listed x keep)
  · exact Or.inr forbid

theorem pair_table (n parent : Nat) (profiles : Nat → Nat) (excluded : Catalogue.Id → Bool)
    (rules : List Pair) (valid : rules.all (checkPair parent excluded) = true)
    (cols : Feature → Nat) (hcols : cols = column profiles n)
    (x y : Fin n) (c : Fin 4) (listed : List (Fin n))
    (allBits : positiveMask listed ||| unionMask (atLeft x.val c) (rules.map (pairWith n cols))
      = 2^n-1) :
    y ∈ listed ∨ ∃ w, excluded (modelId w) = true ∧
      ProfileGraph.FullValid (t:=2) (by decide) (Catalogue.sites (modelId w)) parent
        (Catalogue.codes (modelId w)) w
        (chooseTwo (fun a => digit (profiles x.val) a.val) (fun a => digit (profiles y.val) a.val))
        (fun _ _ => c) := by
  subst cols
  rcases pair_sound n parent _ profiles excluded rules valid x y c allBits with keep | forbid
  · exact Or.inl (mem_of_positive listed y keep)
  · exact Or.inr forbid

end Erdos132.Coverage.ProfileTables
#print axioms Erdos132.Coverage.ProfileTables.mem_of_positive
#print axioms Erdos132.Coverage.ProfileTables.columns_eq
#print axioms Erdos132.Coverage.ProfileTables.single_table
#print axioms Erdos132.Coverage.ProfileTables.pair_table
