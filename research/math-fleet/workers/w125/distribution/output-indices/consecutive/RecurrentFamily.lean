import Init

namespace A087597.W125.RecurrentRuns

abbrev Digit := Fin 10

def gap (a b : Digit) : Nat := (a.val-b.val)+(b.val-a.val)

/-- A physical walk through decimal digits, recording its unsigned edge lengths. -/
inductive Walk : Digit → List Nat → Digit → Prop
  | nil (d : Digit) : Walk d [] d
  | step {a b c : Digit} {rest : List Nat} : Walk b rest c → Walk a (gap a b :: rest) c

def edges (a : Digit) : List Digit → List Nat
  | [] => []
  | b::tail => gap a b :: edges b tail

theorem path_ok (a : Digit) (p : List Digit) : ∃ b, Walk a (edges a p) b := by
  induction p generalizing a with
  | nil => exact ⟨a, .nil a⟩
  | cons d rest ih =>
    obtain ⟨b,h⟩ := ih d
    exact ⟨b,.step h⟩

theorem stretch_one {a b c : Digit} {l : List Nat} (h : Walk b l c) (t : Nat) :
    Walk a (List.replicate (2*t+1) (gap a b) ++ l) c := by
  induction t with
  | zero => exact Walk.step h
  | succ t ih =>
    have twice := Walk.step (a:=a) (Walk.step (a:=b) ih)
    have eqGap : gap b a = gap a b := Nat.add_comm _ _
    rw [eqGap] at twice
    have e : 2*(t+1)+1=(2*t+1)+1+1 := by omega
    simpa only [e,List.replicate_succ,List.cons_append] using twice

abbrev Plan := List (Nat × Bool)

def expand (h : Nat) : Plan → List Nat
  | [] => []
  | (d,false)::rest => d :: expand h rest
  | (d,true)::rest => List.replicate (2*h+1) d ++ expand h rest

theorem expand_walk {a b : Digit} (p : Plan) (h : Nat)
    (walk : Walk a (p.map Prod.fst) b) : Walk a (expand h p) b := by
  induction p generalizing a with
  | nil => exact walk
  | cons entry rest ih =>
    rcases entry with ⟨d,flag⟩
    simp only [List.map_cons] at walk
    cases walk with
    | step remaining =>
      cases flag
      · exact Walk.step (ih remaining)
      · exact stretch_one (ih remaining) h

def plain (l : List Nat) : Plan := l.map fun d => (d,false)

theorem expand_plain (h : Nat) (l : List Nat) : expand h (plain l)=l := by
  induction l with
  | nil => rfl
  | cons d l ih => exact congrArg (List.cons d) ih

theorem expand_append (h : Nat) (p q : Plan) :
    expand h (p++q)=expand h p ++ expand h q := by
  induction p with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨d,f⟩
    cases f <;> simp only [List.cons_append,expand,ih,List.append_assoc]

structure Block where
  digit : Nat
  tail : List Nat
  deriving Inhabited

structure Row where
  head : List Nat
  p : Block
  q : Block
  r : Block
  s : Block
  first : Digit
  path : List Digit
  deriving Inhabited

def Block.plan (b : Block) : Plan := (b.digit,true)::plain (b.digit::b.tail)
def Block.word (b : Block) (h : Nat) := List.replicate (2*h+2) b.digit ++ b.tail
theorem block_expand (b : Block) (h : Nat) : expand h b.plan = b.word h := by
  rw [Block.plan,expand,expand_plain,Block.word]
  change List.replicate (2*h+1) b.digit ++ (List.replicate 1 b.digit ++ b.tail) = _
  rw [←List.append_assoc,List.replicate_append_replicate]

def Row.plan (v : Row) := plain v.head ++ v.p.plan ++ v.q.plan ++ v.r.plan ++ v.s.plan
def Row.word (v : Row) (h : Nat) := v.head ++ v.p.word h ++ v.q.word h ++ v.r.word h ++ v.s.word h
theorem row_expand (v : Row) (h : Nat) : expand h v.plan = v.word h := by
  simp only [Row.plan,Row.word,expand_append,expand_plain,block_expand]

def readDigits (start : Int) (w : List Nat) := w.foldl (fun (x : Int) (d : Nat) => 10*x+(d:Int)) start

theorem read_shift (w : List Nat) (a b : Int) :
    readDigits (a+b) w = a*10^w.length + readDigits b w := by
  induction w generalizing a b with
  | nil => simp [readDigits]
  | cons d rest ih =>
    change readDigits (10*(a+b)+(d:Int)) rest = a*10^(rest.length+1)+readDigits (10*b+(d:Int)) rest
    have h := ih (10*a) (10*b+(d:Int))
    have he : 10*(a+b)+(d:Int)=10*a+(10*b+(d:Int)) := by grind
    rw [he,h,Int.pow_succ]
    grind

theorem read_copies (n d : Nat) (a : Int) :
    9*readDigits a (List.replicate n d) = (9*a+(d:Int))*10^n-(d:Int) := by
  induction n generalizing a with
  | zero => simp [readDigits]
  | succ n ih =>
    rw [List.replicate_succ]
    change 9*readDigits (10*a+(d:Int)) (List.replicate n d) = _
    rw [ih,Int.pow_succ]
    grind

def field (b : Block) (v x : Int) : Int :=
  (v+(b.digit:Int))*x + 9*readDigits 0 b.tail - 1000000*(b.digit:Int)

theorem block_read (b : Block) (h : Nat) (a : Int) (len : b.tail.length=6) :
    9*readDigits a (b.word h) = field b (9*a) (10^(2*h+8)) := by
  let c := readDigits a (List.replicate (2*h+2) b.digit)
  have hval := read_copies (2*h+2) b.digit a
  change 9*c = _ at hval
  change 9*((List.replicate (2*h+2) b.digit ++ b.tail).foldl (fun (x : Int) (d : Nat) => 10*x+(d:Int)) a) = _
  rw [List.foldl_append]
  change 9*readDigits c b.tail = _
  have hrs := read_shift b.tail c 0
  rw [Int.add_zero,len] at hrs
  have power : (10:Int)^(2*h+8)=10^(2*h+2)*1000000 := by
    rw [show 2*h+8=(2*h+2)+6 by omega,Int.pow_add]
    rfl
  rw [hrs,power]
  unfold field
  grind


def offsetTerm (b : Block) : Int := 9*readDigits 0 b.tail - 1000000*(b.digit:Int)

def coeffsOk (v : Row) (s : Int) : Prop :=
  let z := 3*s-33
  2*(9*readDigits 0 v.head+(v.p.digit:Int))=1000000 ∧
  2*(offsetTerm v.p+(v.q.digit:Int))=1000000 ∧
  2*(offsetTerm v.q+(v.r.digit:Int))=250000+2000*z+3000 ∧
  2*(offsetTerm v.r+(v.s.digit:Int))=1000*z+1500 ∧
  2*offsetTerm v.s=z*(z+3)

instance (v : Row) (s : Int) : Decidable (coeffsOk v s) := by unfold coeffsOk; infer_instance

def rowPoly (v : Row) (x : Int) :=
  field v.s (field v.r (field v.q (field v.p (9*readDigits 0 v.head) x) x) x) x

theorem poly_square (v : Row) (s x : Int) (ok : coeffsOk v s) :
    2*rowPoly v x = (1000*x*x+500*x+3*s-33)*(1000*x*x+500*x+3*s-30) := by
  obtain ⟨h4,h3,h2,h1,h0⟩ := ok
  unfold rowPoly field
  unfold offsetTerm at h3 h2 h1 h0
  grind

theorem read_append (a : Int) (w v : List Nat) :
    readDigits a (w++v)=readDigits (readDigits a w) v := List.foldl_append

theorem row_read (v : Row) (h : Nat)
    (hp : v.p.tail.length=6) (hq : v.q.tail.length=6)
    (hr : v.r.tail.length=6) (hs : v.s.tail.length=6) :
    9*readDigits 0 (v.word h) = rowPoly v (10^(2*h+8)) := by
  simp only [Row.word,read_append]
  rw [block_read v.s h _ hs,block_read v.r h _ hr,block_read v.q h _ hq,block_read v.p h _ hp]
  rfl

/-- (10^(2h+8)−1)/3, expressed without division. -/
def thirds : Nat → Int
  | 0 => 33333333
  | h+1 => 100*thirds h+33

theorem thirds_eq (h : Nat) : (10:Int)^(2*h+8) = 3*thirds h+1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [show 2*(h+1)+8=(2*h+8)+2 by omega,Int.pow_add,ih]
    change (3*thirds h+1)*(10:Int)^2=3*(100*thirds h+33)+1
    grind

/-- The first triangular index in the parametric 51-term interval. -/
def firstIndex (h : Nat) : Int := 3000*thirds h*thirds h+2500*thirds h+489

theorem index_eq (h : Nat) (s : Int) :
    3*(firstIndex h+s)=1000*(10:Int)^(2*h+8)*10^(2*h+8)+500*10^(2*h+8)+3*s-33 := by
  rw [thirds_eq]
  unfold firstIndex
  grind

def table : Array Row := #[
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,1,4,9,9]⟩,⟨9,[9,9,8,2,5,0]⟩,⟨0,[0,0,0,0,5,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,4,5,9,0,9,0,9,0,9,1,3,8,8,8,8,8,8,8,8,3,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,1,8,3,3]⟩,⟨3,[3,3,1,7,5,0]⟩,⟨0,[0,0,0,0,4,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,1,9,6,9,6,9,6,3,2,9,4,4,4,4,4,4,4,4,0,5]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,2,1,6,6]⟩,⟨6,[6,6,5,2,5,0]⟩,⟨0,[0,0,0,0,3,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,0,1,7,1,7,1,7,1,6,8,3,3,3,3,3,3,3,3,0,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,2,4,9,9]⟩,⟨9,[9,9,8,7,5,0]⟩,⟨0,[0,0,0,0,2,8]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,4,0,9,0,9,0,9,0,8,1,6,6,6,6,6,6,6,6,8,0]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,2,8,3,3]⟩,⟨3,[3,3,2,2,5,0]⟩,⟨0,[0,0,0,0,2,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,0,8,5,8,5,8,5,8,6,4,9,9,9,9,9,9,9,9,7,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,3,1,6,6]⟩,⟨6,[6,6,5,7,5,0]⟩,⟨0,[0,0,0,0,1,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,5,6,0,6,0,6,0,6,1,8,3,3,3,3,3,3,3,3,2,7]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,3,4,9,9]⟩,⟨9,[9,9,9,2,5,0]⟩,⟨0,[0,0,0,0,1,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,5,9,0,9,0,9,0,9,0,2,7,7,7,7,7,7,7,7,6,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,3,8,3,3]⟩,⟨3,[3,3,2,7,5,0]⟩,⟨0,[0,0,0,0,0,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,4,1,9,6,9,6,9,6,3,1,8,3,3,3,3,3,3,3,3,3,9]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,4,1,6,6]⟩,⟨6,[6,6,6,2,5,0]⟩,⟨0,[0,0,0,0,0,3]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,6,7,1,7,1,7,1,7,1,3,8,8,8,8,8,8,8,8,8,5]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,4,4,9,9]⟩,⟨9,[9,9,9,7,5,0]⟩,⟨0,[0,0,0,0,0,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,0,4,0,9,0,9,0,9,0,9,2,7,7,7,7,7,7,7,7,7,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,4,8,3,3]⟩,⟨3,[3,3,3,2,5,0]⟩,⟨0,[0,0,0,0,0,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,4,0,8,5,8,5,8,5,8,5,3,8,8,8,8,8,8,8,8,8,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,5,1,6,6]⟩,⟨6,[6,6,6,7,5,0]⟩,⟨0,[0,0,0,0,0,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,7,6,0,6,0,6,0,6,0,7,2,2,2,2,2,2,2,2,2,2]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,5,5,0,0]⟩,⟨0,[0,0,0,2,5,0]⟩,⟨0,[0,0,0,0,0,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,7,2,2,2,2,2,2,2,2,0,5,5,5,5,5,5,5,5,5,4]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,5,8,3,3]⟩,⟨3,[3,3,3,7,5,0]⟩,⟨0,[0,0,0,0,0,3]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,6,1,9,6,9,6,9,6,3,0,7,2,2,2,2,2,2,2,2,2,5]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,6,1,6,6]⟩,⟨6,[6,6,7,2,5,0]⟩,⟨0,[0,0,0,0,0,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,8,7,1,7,1,7,1,7,0,2,7,7,7,7,7,7,7,7,7,1]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,6,5,0,0]⟩,⟨0,[0,0,0,7,5,0]⟩,⟨0,[0,0,0,0,1,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,0,6,1,1,1,1,1,1,1,1,8,3,3,3,3,3,3,3,3,2,2]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,6,8,3,3]⟩,⟨3,[3,3,4,2,5,0]⟩,⟨0,[0,0,0,0,1,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,8,0,3,0,3,0,3,0,4,2,7,7,7,7,7,7,7,7,6,1]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,7,1,6,6]⟩,⟨6,[6,6,7,7,5,0]⟩,⟨0,[0,0,0,0,2,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,9,8,2,8,2,8,2,8,1,8,3,3,3,3,3,3,3,3,1,0]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,7,5,0,0]⟩,⟨0,[0,0,1,2,5,0]⟩,⟨0,[0,0,0,0,2,8]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,2,9,4,4,4,4,4,4,4,3,1,6,6,6,6,6,6,6,6,8,0]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,7,8,3,3]⟩,⟨3,[3,3,4,7,5,0]⟩,⟨0,[0,0,0,0,3,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,2,3,4,5,6,8,1,9,6,9,6,9,6,3,7,0,5,5,5,5,5,5,5,5,2,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,8,1,6,6]⟩,⟨6,[6,6,8,2,5,0]⟩,⟨0,[0,0,0,0,4,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,0,8,9,3,9,3,9,3,9,1,3,8,8,8,8,8,8,8,8,4,9]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,8,5,0,0]⟩,⟨0,[0,0,1,7,5,0]⟩,⟨0,[0,0,0,0,5,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,0,8,3,3,3,3,3,3,3,2,9,4,4,4,4,4,4,4,4,9,4]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,8,8,3,3]⟩,⟨3,[3,3,5,2,5,0]⟩,⟨0,[0,0,0,0,6,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,0,8,0,3,0,3,0,3,0,5,3,8,8,8,8,8,8,8,8,2,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,9,1,6,6]⟩,⟨6,[6,6,8,7,5,0]⟩,⟨0,[0,0,0,0,7,8]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,0,9,8,2,8,2,8,2,8,0,7,2,2,2,2,2,2,2,2,9,1]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,9,5,0,0]⟩,⟨0,[0,0,2,2,5,0]⟩,⟨0,[0,0,0,0,9,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,0,9,4,4,4,4,4,4,4,2,4,9,9,9,9,9,9,9,9,0,1]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,2,9,8,3,3]⟩,⟨3,[3,3,5,7,5,0]⟩,⟨0,[0,0,0,1,0,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,0,9,1,4,1,4,1,4,7,2,9,4,4,4,4,4,4,4,3,3,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,0,1,6,6]⟩,⟨6,[6,6,9,2,5,0]⟩,⟨0,[0,0,0,1,2,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,1,1,0,6,0,6,0,6,0,9,7,2,2,2,2,2,2,2,1,3,3]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,0,5,0,0]⟩,⟨0,[0,0,2,7,5,0]⟩,⟨0,[0,0,0,1,3,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,5,5,0,0,0,0,0,0,0,2,9,4,4,4,4,4,4,4,3,0,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,0,8,3,3]⟩,⟨3,[3,3,6,2,5,0]⟩,⟨0,[0,0,0,1,5,3]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,1,1,9,6,9,6,9,6,9,3,1,6,6,6,6,6,6,6,5,0,3]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,1,1,6,6]⟩,⟨6,[6,6,9,7,5,0]⟩,⟨0,[0,0,0,1,7,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,7,8,9,3,9,3,9,3,9,0,7,2,2,2,2,2,2,2,1,8,7]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,1,5,0,0]⟩,⟨0,[0,0,3,2,5,0]⟩,⟨0,[0,0,0,1,9,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,2,7,7,7,7,7,7,7,4,6,1,1,1,1,1,1,1,0,9,9]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,1,8,3,3]⟩,⟨3,[3,3,6,7,5,0]⟩,⟨0,[0,0,0,2,1,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,1,0,8,5,8,5,8,5,2,8,1,6,6,6,6,6,6,6,8,9,9]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,2,1,6,6]⟩,⟨6,[6,7,0,2,5,0]⟩,⟨0,[0,0,0,2,3,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,1,2,8,2,8,2,8,1,1,3,8,8,8,8,8,8,8,6,3,2]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,2,5,0,0]⟩,⟨0,[0,0,3,7,5,0]⟩,⟨0,[0,0,0,2,5,3]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,1,6,6,6,6,6,6,6,9,2,7,7,7,7,7,7,7,5,0,3]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,2,8,3,3]⟩,⟨3,[3,3,7,2,5,0]⟩,⟨0,[0,0,0,2,7,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,1,9,6,9,6,9,6,9,2,0,5,5,5,5,5,5,5,7,0,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,3,1,6,6]⟩,⟨6,[6,7,0,7,5,0]⟩,⟨0,[0,0,0,3,0,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,0,1,7,1,7,1,7,0,0,7,2,2,2,2,2,2,2,5,5,5]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,3,5,0,0]⟩,⟨0,[0,0,4,2,5,0]⟩,⟨0,[0,0,0,3,2,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,0,5,5,5,5,5,5,5,9,7,2,2,2,2,2,2,2,5,3,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,3,8,3,3]⟩,⟨3,[3,3,7,7,5,0]⟩,⟨0,[0,0,0,3,5,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,0,8,5,8,5,8,5,2,9,2,7,7,7,7,7,7,7,4,9,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,4,1,6,6]⟩,⟨6,[6,7,1,2,5,0]⟩,⟨0,[0,0,0,3,7,8]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,5,1,2,8,2,8,2,8,1,2,0,5,5,5,5,5,5,5,2,9,1]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,4,5,0,0]⟩,⟨0,[0,0,4,7,5,0]⟩,⟨0,[0,0,0,4,0,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,5,1,6,6,6,6,6,6,6,2,9,4,4,4,4,4,4,4,0,0,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,4,8,3,3]⟩,⟨3,[3,3,8,2,5,0]⟩,⟨0,[0,0,0,4,3,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,5,1,9,6,9,6,9,6,9,1,3,8,8,8,8,8,8,8,4,1,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,5,1,6,6]⟩,⟨6,[6,7,1,7,5,0]⟩,⟨0,[0,0,0,4,6,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,8,7,1,7,1,7,1,8,7,0,5,5,5,5,5,5,5,1,7,2]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,5,5,0,0]⟩,⟨0,[0,0,5,2,5,0]⟩,⟨0,[0,0,0,4,9,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,7,2,7,7,7,7,7,7,7,2,0,5,5,5,5,5,5,5,9,0,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,5,8,3,3]⟩,⟨3,[3,3,8,7,5,0]⟩,⟨0,[0,0,0,5,2,8]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,2,5,0,8,5,8,5,8,5,8,0,7,2,2,2,2,2,2,2,7,9,1]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,6,1,6,6]⟩,⟨6,[6,7,2,2,5,0]⟩,⟨0,[0,0,0,5,6,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,0,1,0,3,9,8,2,8,2,8,2,9,7,9,4,4,4,4,4,4,4,9,3,2]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,6,5,0,0]⟩,⟨0,[0,0,5,7,5,0]⟩,⟨0,[0,0,0,5,9,5]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,1,7,2,2,2,2,2,2,2,7,0,5,5,5,5,5,5,5,0,9,4]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,6,8,3,3]⟩,⟨3,[3,3,9,2,5,0]⟩,⟨0,[0,0,0,6,3,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,7,1,9,6,9,6,9,6,9,0,2,7,7,7,7,7,7,7,1,4,4]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,7,1,6,6]⟩,⟨6,[6,7,2,7,5,0]⟩,⟨0,[0,0,0,6,6,6]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,2,3,4,5,6,9,2,3,9,3,9,3,9,2,0,7,2,2,2,2,2,2,2,8,2,8]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,7,5,0,0]⟩,⟨0,[0,0,6,2,5,0]⟩,⟨0,[0,0,0,7,0,3]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,1,8,3,3,3,3,3,3,3,9,7,2,2,2,2,2,2,2,9,9,6]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,7,8,3,3]⟩,⟨3,[3,3,9,7,5,0]⟩,⟨0,[0,0,0,7,4,1]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,0,1,2,3,4,1,8,0,3,0,3,0,3,0,9,2,7,7,7,7,7,7,7,0,4,3]⟩,
  ⟨[5,5,5,5,5],⟨5,[6,1,1,1,1,1]⟩,⟨1,[1,3,8,1,6,6]⟩,⟨6,[6,7,3,2,5,0]⟩,⟨0,[0,0,0,7,8,0]⟩,1,[6,1,6,1,6,1,6,0,1,0,1,2,3,4,5,6,9,1,2,8,2,8,2,8,1,4,2,7,7,7,7,7,7,7,0,8,8]⟩
]

def entry (s : Fin 51) := table[s.val]!

set_option maxRecDepth 20000 in
theorem facts : ∀ s : Fin 51,
    let v := entry s
    edges v.first v.path = v.plan.map Prod.fst ∧ 0<v.first.val ∧ coeffsOk v (s.val:Int) ∧
    v.p.tail.length=6 ∧ v.q.tail.length=6 ∧ v.r.tail.length=6 ∧ v.s.tail.length=6 := by decide

private theorem finish {v p n s x : Int} (hv : 9*v=p)
    (hp : 2*p=(1000*x*x+500*x+3*s-33)*(1000*x*x+500*x+3*s-30))
    (hn : 3*n=1000*x*x+500*x+3*s-33) : 2*v=n*(n+1) := by grind

/-- Every triangle in the recurring 51-term interval is the decimal value of an actual
walk's adjacent differences. The initial digit is nonzero. The parameter is k=2h+8. -/
theorem recurrent_fifty_one (h : Nat) (s : Fin 51) :
    ∃ (a b : Digit) (w : List Nat), 0<a.val ∧ Walk a w b ∧
    2*readDigits 0 w=(firstIndex h+s.val)*(firstIndex h+s.val+1) := by
  let v := entry s
  obtain ⟨hedges,hfirst,hcoeff,hp,hq,hr,hs⟩ := facts s
  obtain ⟨b,hpath⟩ := path_ok v.first v.path
  change edges v.first v.path = v.plan.map Prod.fst at hedges
  rw [hedges] at hpath
  have hw := expand_walk v.plan h hpath
  rw [row_expand] at hw
  refine ⟨v.first,b,v.word h,hfirst,hw,?_⟩
  have val := row_read v h hp hq hr hs
  have pol := poly_square v (s.val:Int) (10^(2*h+8)) hcoeff
  have idx := index_eq h (s.val:Int)
  exact finish val pol idx

#print axioms A087597.W125.RecurrentRuns.recurrent_fifty_one

private theorem thirds_ge (h : Nat) : (h:Int) ≤ thirds h := by
  induction h with
  | zero => decide
  | succ h ih =>
    change ((h+1:Nat):Int) ≤ 100*thirds h+33
    omega

private theorem first_ge (h : Nat) : (h:Int) ≤ firstIndex h := by
  have h1 := thirds_ge h
  have h0 : 0 ≤ thirds h := by omega
  have hp : 0 ≤ 3000*thirds h*thirds h := Int.mul_nonneg (Int.mul_nonneg (by decide) h0) h0
  unfold firstIndex
  omega

/-- No upper bound on the starts of physically realized runs of 51 triangular outputs. -/
theorem arbitrarily_large_runs (B : Nat) : ∃ (j : Int), (B:Int)<j ∧ ∀ s : Fin 51,
    ∃ (a b : Digit) (w : List Nat), 0<a.val ∧ Walk a w b ∧
    2*readDigits 0 w=(j+s.val)*(j+s.val+1) := by
  refine ⟨firstIndex (B+1),?_,recurrent_fifty_one (B+1)⟩
  have h := first_ge (B+1)
  omega

#print axioms A087597.W125.RecurrentRuns.arbitrarily_large_runs

end A087597.W125.RecurrentRuns
