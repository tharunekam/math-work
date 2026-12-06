import Init

/-! A one-step cyclic Rule 30 preimage parser. Its input order is right to
left, so each token 110 ends in the white symbol in the scan direction. -/
namespace Rule30VacuumParser

abbrev Pair := Fin 4
def pair (u v : Bool) : Pair := ⟨((if u then 2 else 0)+(if v then 1 else 0))%4,Nat.mod_lt _ (by decide)⟩
def tr (b : Bool) (s : Pair) : Pair :=
  pair (b ^^ (s.val.testBit 1 || s.val.testBit 0)) (s.val.testBit 1)

theorem local_left (a b c : Bool) : tr (a ^^ (b || c)) (pair b c)=pair a b := by
  revert a b c
  decide

def run : List Bool→Pair→Pair
  | [],s=>s
  | b::xs,s=>run xs (tr b s)

theorem run_append (xs ys : List Bool) (s : Pair) : run (xs++ys) s=run ys (run xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih => exact ih (tr b s)

def ones : Nat→List Bool
  | 0=>[]
  | n+1=>true::ones n

private theorem ones_add (m n : Nat) : ones (m+n)=ones m++ones n := by
  induction m with
  | zero => simp [ones]
  | succ m ih => simp [Nat.succ_add,ones,ih]

theorem fourth_one : ∀s : Pair, run (ones 4) s=tr true s := by decide

theorem triple_reduction (k : Nat) (s : Pair) : run (ones (3*k+1)) s=tr true s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)+1=3+(3*k+1) by omega,ones_add,run_append,ih]
    exact fourth_one s

theorem reset_base : ∀ (e : Bool) (s q : Pair),
    tr e (tr false (tr true (tr false s)))=tr e (tr false (tr true (tr false q))) := by decide

/-- Any run of ones 1 mod 3 bracketed by two zeros resets on reading one
more bit. Its length has no upper restriction. -/
theorem residue_one_resets (k : Nat) (e : Bool) (s q : Pair) :
    run ([false]++ones (3*k+1)++[false,e]) s=run ([false]++ones (3*k+1)++[false,e]) q := by
  simp only [run_append,triple_reduction,run]
  exact reset_base e s q

inductive Token where | zero | two | three
deriving DecidableEq

def code : Token→List Bool
  | .zero=>[false]
  | .two=>[true,true,false]
  | .three=>[true,true,true]

def tagged : Bool→Bool→Pair
  | _,false=>0
  | false,true=>3
  | true,true=>2

def tag : Token→Bool | .zero=>false | .two=>true | .three=>true
def flip : Token→Bool | .zero=>false | .two=>true | .three=>false

theorem token_action (t : Token) (q b : Bool) :
    run (code t) (tagged q b)=tagged (tag t) (b ^^ flip t) := by
  cases t <;> cases q <;> cases b <;> decide

def word : List Token→List Bool
  | []=>[]
  | t::ts=>code t++word ts

def finalTag : List Token→Bool→Bool
  | [],b=>b
  | t::ts,_=>finalTag ts (tag t)

def parity : List Token→Bool
  | []=>false
  | t::ts=>flip t ^^ parity ts

private theorem xor_assoc (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem parse (ts : List Token) (q b : Bool) :
    run (word ts) (tagged q b)=tagged (finalTag ts q) (b ^^ parity ts) := by
  induction ts generalizing q b with
  | nil => cases b <;> rfl
  | cons t ts ih => rw [word,run_append,token_action,ih,finalTag,parity,xor_assoc]

/-- With a closed parser tag the odd residue-two parity swaps the two
distinct states. -/
theorem swap (ts : List Token) (q : Bool) (closed : finalTag ts q=q) (odd : parity ts=true) :
    let u:=tagged q false
    let v:=tagged q true
    u≠v ∧ run (word ts) u=v ∧ run (word ts) v=u := by
  dsimp only
  rw [parse,parse,closed,odd]
  cases q <;> decide

end Rule30VacuumParser
#print axioms Rule30VacuumParser.local_left
#print axioms Rule30VacuumParser.residue_one_resets
#print axioms Rule30VacuumParser.parse
#print axioms Rule30VacuumParser.swap
