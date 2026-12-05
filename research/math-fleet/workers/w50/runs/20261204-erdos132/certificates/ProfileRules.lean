module
public import ProfileGraph
public import CoverageCatalogue
public section
namespace Erdos132.Coverage.ProfileRules
open Erdos132.Coverage
open Erdos132.Coverage.ProfileMask
open Erdos132.Coverage.ProfileGraph
open Erdos132.Coverage.Catalogue

@[expose] def modelId (w : Nat) : Id := ⟨(w%65536)%5525,Nat.mod_lt _ (by decide)⟩

structure Single where
  word : Nat
  req : Nat

structure Pair where
  word : Nat
  leftReq : Nat
  rightReq : Nat
  shade : Fin 4

@[expose] def chooseTwo {α : Type} (a b : α) (i : Fin 2) : α := if i = 0 then a else b

@[expose] def checkSingle (parent : Nat) (excluded : Id → Bool) (r : Single) : Bool :=
  excluded (modelId r.word) && decide (PartialValid (t:=1) (by decide)
    (sites (modelId r.word)) parent (codes (modelId r.word)) r.word
    (fun _ => known r.req) (fun _ _ => 0))

@[expose] def checkPair (parent : Nat) (excluded : Id → Bool) (r : Pair) : Bool :=
  excluded (modelId r.word) && decide (PartialValid (t:=2) (by decide)
    (sites (modelId r.word)) parent (codes (modelId r.word)) r.word
    (chooseTwo (known r.leftReq) (known r.rightReq)) (fun _ _ => r.shade))

@[expose] def singleRegion (n : Nat) (profiles : Nat → Nat) (r : Single) : Nat :=
  support n (column profiles n) (features r.req)

@[expose] def pairRegion (n : Nat) (profiles : Nat → Nat) (r : Pair) : Rectangle :=
  ⟨support n (column profiles n) (features r.leftReq),
   support n (column profiles n) (features r.rightReq),
   r.shade,r.word⟩

/-- The bit-set covering check yields either a listed single or a genuinely
embedded excluded pattern in the actual seven-site graph. -/
theorem single_sound (n parent positive : Nat) (profiles : Nat → Nat) (excluded : Id → Bool)
    (rules : List Single) (valid : rules.all (checkSingle parent excluded) = true)
    (allBits : positive ||| unionMask (singleRegion n profiles) rules = 2^n-1) (j : Fin n) :
    positive.testBit j.val = true ∨ ∃ w, excluded (modelId w) = true ∧
      FullValid (t:=1) (by decide) (sites (modelId w)) parent (codes (modelId w)) w
        (fun _ a => digit (profiles j.val) a.val) (fun _ _ => 0) := by
  rcases covers (singleRegion n profiles) rules positive n allBits j with pos | ⟨r,mem,hit⟩
  · exact Or.inl pos
  · have h := (List.all_eq_true.mp valid) r mem
    obtain ⟨admitted,ev⟩ := Bool.and_eq_true_iff.mp h
    refine Or.inr ⟨r.word,admitted,fullValid (of_decide_eq_true ev) ?_⟩
    intro v a c ha
    exact extends_of_hit hit a c ha

/-- The rectangular covering check yields either a listed pair or an excluded
induced pattern in this eight-site graph with these two concrete profiles. -/
theorem pair_sound (n parent positive : Nat) (profiles : Nat → Nat) (excluded : Id → Bool)
    (rules : List Pair) (valid : rules.all (checkPair parent excluded) = true)
    (x y : Fin n) (c : Fin 4)
    (allBits : positive ||| unionMask (atLeft x.val c) (rules.map (pairRegion n profiles)) = 2^n-1) :
    positive.testBit y.val = true ∨ ∃ w, excluded (modelId w) = true ∧
      FullValid (t:=2) (by decide) (sites (modelId w)) parent (codes (modelId w)) w
        (chooseTwo (fun a => digit (profiles x.val) a.val) (fun a => digit (profiles y.val) a.val))
        (fun _ _ => c) := by
  rcases pair_covers (rules.map (pairRegion n profiles)) n positive x.val c allBits y with
      pos | ⟨q,mem,left,shade,right⟩
  · exact Or.inl pos
  · obtain ⟨r,rmem,rfl⟩ := List.mem_map.mp mem
    change r.shade = c at shade
    subst c
    have h := (List.all_eq_true.mp valid) r rmem
    obtain ⟨admitted,ev⟩ := Bool.and_eq_true_iff.mp h
    refine Or.inr ⟨r.word,admitted,fullValid (of_decide_eq_true ev) ?_⟩
    intro v a d hd
    by_cases z : v = 0
    · simpa only [chooseTwo,if_pos z] using (extends_of_hit left a d (by simpa only [chooseTwo,if_pos z] using hd))
    · simpa only [chooseTwo,if_neg z] using (extends_of_hit right a d (by simpa only [chooseTwo,if_neg z] using hd))

end Erdos132.Coverage.ProfileRules
#print axioms Erdos132.Coverage.ProfileRules.single_sound
#print axioms Erdos132.Coverage.ProfileRules.pair_sound
