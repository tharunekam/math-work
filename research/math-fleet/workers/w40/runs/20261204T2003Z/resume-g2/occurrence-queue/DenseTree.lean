import MaskSolver

namespace W40DenseTree
open W40MaskSolver (Good Models Plan truth flip)

inductive Rows where
  | empty
  | leaf (mask : Nat)
  | node (mask : Nat) (a b : Rows)

def bits : Rows → Nat
  | .empty => 0
  | .leaf m | .node m _ _ => m

def adjacent : List Rows → List Rows
  | a::b::xs => .node (bits a ||| bits b) a b :: adjacent xs
  | xs => xs

def merge : Nat → List Rows → Rows
  | 0,rs => rs.headD .empty
  | _+1,[] => .empty
  | _+1,[a] => a
  | n+1,rs => merge n (adjacent rs)

def build (ms : List Nat) := merge 16 (ms.map Rows.leaf)

def Sound (v : Nat → Bool) : Rows → Prop
  | .empty => True
  | .leaf m => Models v m
  | .node _ a b => Sound v a ∧ Sound v b

private theorem adj_sound {v : Nat → Bool} : ∀ (rs : List Rows), (∀ r ∈ rs, Sound v r) →
    ∀ t ∈ adjacent rs, Sound v t
  | [],_,t,ht => by cases ht
  | [a],h,t,ht => h t ht
  | a::b::rs,h,t,ht => by
    rcases List.mem_cons.mp ht with rfl | hr
    · exact ⟨h a (by simp),h b (by simp)⟩
    · exact adj_sound rs (fun r hr => h r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) t hr

private theorem merge_sound {v : Nat → Bool} : ∀ (n : Nat) (rs : List Rows),
    (∀ r ∈ rs,Sound v r) → Sound v (merge n rs)
  | 0,[],_ => True.intro
  | 0,a::_,h => h a (List.mem_cons_self ..)
  | _+1,[],_ => True.intro
  | _+1,[a],h => h a (List.mem_cons_self ..)
  | n+1,a::b::rs,h => merge_sound n _ (adj_sound (a::b::rs) h)

theorem build_sound (rows : List Nat) {v : Nat → Bool} (h : ∀ m ∈ rows, Models v m) :
    Sound v (build rows) := by
  apply merge_sound
  intro r hr
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
  exact h m hm

structure State where
  excluded : Nat
  pending : List Nat

def Result (v : Nat → Bool) : Option State → Prop
  | none => False
  | some s => Good v s.excluded

private theorem chain {v : Nat → Bool} {o : Option State} {f : State → Option State}
    (ho : Result v o) (hf : ∀ s, Good v s.excluded → Result v (f s)) : Result v (o.bind f) := by
  cases o with
  | none => exact ho
  | some s => exact hf s ho

def visit (s : State) (row : Nat) : Option State := do
  let next ← W40MaskSolver.step s.excluded row
  let queued := if next = s.excluded then s.pending else (next ^^^ s.excluded).log2 :: s.pending
  return ⟨next,queued⟩

theorem visit_good {v : Nat → Bool} {row : Nat} {s : State} (hm : Models v row) (hg : Good v s.excluded) :
    Result v (visit s row) := by
  have h := W40MaskSolver.step_valid hg hm
  cases e : W40MaskSolver.step s.excluded row with
  | none => simpa [visit,e] using (show False from by simp [e,W40MaskSolver.Invariant] at h)
  | some next =>
    have good : Good v next := by simpa [e,W40MaskSolver.Invariant] using h
    simpa [visit,e,Result] using good

def query (b : Option Nat) : Rows → State → Option State
  | .empty,s => some s
  | .leaf m,s => if b.all (fun bit => m.testBit bit) then visit s m else some s
  | .node m a c,s =>
    if b.all (fun bit => m.testBit bit) then (query b a s).bind (query b c)
    else some s

theorem query_good {v : Nat → Bool} (b : Option Nat) (rs : Rows) (hm : Sound v rs) (s : State)
    (hg : Good v s.excluded) : Result v (query b rs s) := by
  induction rs generalizing s with
  | empty => exact hg
  | leaf m =>
    unfold query
    split
    · exact visit_good hm hg
    · exact hg
  | node m a c ia ic =>
    unfold query
    split
    · exact chain (ia hm.1 s hg) (fun t ht => ic hm.2 t ht)
    · exact hg

def drain (rs : Rows) : Nat → State → Option State
  | 0,s => some s
  | n+1,s =>
    match s.pending with
    | [] => some s
    | b::bs => (query (some b) rs {s with pending:=bs}).bind (drain rs n)

theorem drain_good {v : Nat → Bool} (rs : Rows) (hm : Sound v rs) (n : Nat) (s : State)
    (hg : Good v s.excluded) : Result v (drain rs n s) := by
  induction n generalizing s with
  | zero => exact hg
  | succ n ih =>
    unfold drain
    split
    · exact hg
    · exact chain (query_good _ rs hm _ hg) (fun t ht => ih t ht)

def splitState (s : State) (i : Nat) : State := ⟨s.excluded ||| 2^i,[i]⟩

def branch (rs : Rows) (s : State) : Plan → Bool
  | .leaf => (drain rs 2081 s).isNone
  | .node i a b =>
    match drain rs 2081 s with
    | none => true
    | some t => branch rs (splitState t (flip i)) a && branch rs (splitState t i) b

theorem branch_false {v : Nat → Bool} (rs : Rows) (hm : Sound v rs) (s : State)
    (hg : Good v s.excluded) (p : Plan) (ok : branch rs s p = true) : False := by
  induction p generalizing s with
  | leaf =>
    have h := drain_good rs hm 2081 s hg
    cases e : drain rs 2081 s with
    | none => simp [e,Result] at h
    | some t => simp [branch,e] at ok
  | node i a b ia ib =>
    have h := drain_good rs hm 2081 s hg
    cases e : drain rs 2081 s with
    | none => simp [e,Result] at h
    | some t =>
      have ht : Good v t.excluded := by simpa [e,Result] using h
      simp only [branch,e,Bool.and_eq_true] at ok
      by_cases hi : truth v i
      · exact ia (splitState t (flip i)) (W40MaskSolver.insert ht (fun f => (W40MaskSolver.opposite v i).mp f hi)) ok.1
      · exact ib (splitState t i) (W40MaskSolver.insert ht hi) ok.2

def solve (rows : List Nat) (initial : Nat) (p : Plan) : Bool :=
  let tree := build rows
  match query none tree ⟨initial,[]⟩ with
  | none => true
  | some s => branch tree s p

theorem impossible {v : Nat → Bool} (rows : List Nat) (hm : ∀ m ∈ rows,Models v m)
    (initial : Nat) (hg : Good v initial) (p : Plan) (ok : solve rows initial p = true) : False := by
  have sound := build_sound rows hm
  have hs := query_good none (build rows) sound ⟨initial,[]⟩ hg
  cases e : query none (build rows) ⟨initial,[]⟩ with
  | none => simp [e,Result] at hs
  | some s =>
    have hx : Good v s.excluded := by simpa [e,Result] using hs
    exact branch_false (build rows) sound s hx p (by simpa [solve,e] using ok)

end W40DenseTree
#print axioms W40DenseTree.impossible
