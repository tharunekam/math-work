module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
@[expose] public section

namespace Erdos132.FramedDeck
/-- In decreasing exterior-signature order, a tip stores its signature and its
base-five edge digits to subsequent sites, beginning with the nearest list site. -/
abbrev Tip := Nat × Nat
abbrev Word := List Tip

def eraseDigit (z i : Nat) : Nat :=
  z % (5 ^ i) + z / (5 ^ (i+1)) * (5 ^ i)

def drop : Nat → Word → Word
  | _, [] => []
  | 0, _ :: rest => rest
  | i+1, h :: rest => (h.1,eraseDigit h.2 i) :: drop i rest

/-- Only directs the search. Equality of actual word lists is tested independently. -/
def orderKey : Word → Nat
  | [] => 1
  | h::t => (orderKey t * 4096 + h.1) * 65536 + h.2

inductive Tree where
  | empty
  | node (key : Word) (tips : List Tip) (lower upper : Tree)

def lookup (q : Word) : Tree → List Tip
  | .empty => []
  | .node key tips lower upper =>
    if q=key then tips else if orderKey q < orderKey key then lookup q lower else lookup q upper

def member (bank : Tree) : Word → Bool
  | [] => false
  | h::t => decide (h ∈ lookup t bank)

def join (tail : Word) (x y : Tip) (e : Nat) : Word :=
  (x.1,5*x.2+e)::y::tail

def checkTips (old fresh : Tree) (tail : Word) (tips : List Tip) : Bool :=
  tips.all (fun x => tips.all (fun y => if y.1<x.1 then
    (List.range 5).all (fun e =>
      let w := join tail x y e
      member fresh w || (List.range w.length).any (fun i => !(member old (drop i w))))
    else true))

def checkTree (old fresh : Tree) : Tree → Bool
  | .empty => true
  | .node key tips lower upper =>
    (checkTips old fresh key tips && checkTree old fresh lower) && checkTree old fresh upper

private theorem checked_lookup {old fresh tree : Tree} {tail : Word} {x : Tip}
    (valid : checkTree old fresh tree = true) (hx : x ∈ lookup tail tree) :
    checkTips old fresh tail (lookup tail tree) = true := by
  induction tree with
  | empty => exact False.elim (List.not_mem_nil hx)
  | node key tips lower upper ihl ihu =>
    change (checkTips old fresh key tips && checkTree old fresh lower) && checkTree old fresh upper = true at valid
    obtain ⟨left,ur⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨atNode,lr⟩ := Bool.and_eq_true_iff.mp left
    by_cases eq : tail=key
    · subst key
      simpa only [lookup,if_pos rfl] using atNode
    · by_cases lt : orderKey tail < orderKey key
      · simp only [lookup,if_neg eq,if_pos lt] at hx ⊢
        exact ihl lr hx
      · simp only [lookup,if_neg eq,if_neg lt] at hx ⊢
        exact ihu ur hx

/-- Every complete extension with admissible deletion faces lies in the new bank. -/
theorem covers {old fresh : Tree} (checked : checkTree old fresh old = true)
    (first second : Tip) (tail : Word) (order : second.1 < first.1)
    (faces : ∀ i < (first::second::tail).length, member old (drop i (first::second::tail)) = true) :
    member fresh (first::second::tail) = true := by
  let x : Tip := (first.1,first.2/5)
  let e := first.2%5
  have e5 : e<5 := Nat.mod_lt _ (by decide)
  have low : second ∈ lookup tail old := of_decide_eq_true (faces 0 (by simp))
  have high : x ∈ lookup tail old := by
    have hit := faces 1 (by simp)
    simpa [member,drop,eraseDigit,x] using hit
  have allPairs := checked_lookup checked high
  change (lookup tail old).all _ = true at allPairs
  have tests := List.all_eq_true.mp (List.all_eq_true.mp allPairs x high) second low
  have order' : second.1 < x.1 := order
  rw [if_pos order'] at tests
  have choice := List.all_eq_true.mp tests e (List.mem_range.mpr e5)
  have sp : 5*(first.2/5)+first.2%5 = first.2 := by omega
  have split : join tail x second e = first::second::tail := by
    cases first with
    | mk a b =>
      change (a,5*(b/5)+b%5)::second::tail = (a,b)::second::tail
      change 5*(b/5)+b%5=b at sp
      rw [sp]
  change member fresh (join tail x second e) || (List.range (join tail x second e).length).any
    (fun i => !(member old (drop i (join tail x second e)))) = true at choice
  rw [split] at choice
  rcases Bool.or_eq_true_iff.mp choice with success|bad
  · exact success
  · obtain ⟨i,hi,fail⟩ := List.any_eq_true.mp bad
    rw [faces i (List.mem_range.mp hi)] at fail
    exact Bool.noConfusion fail

end Erdos132.FramedDeck
#print axioms Erdos132.FramedDeck.covers
