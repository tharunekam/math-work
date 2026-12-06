import W51WallCascade

/-! One 19-symbol terminal word resets all five inverse Rule 30
layers. Its final state at each layer is (true,false), and the five
unavoidable output bits of that known stack match the first five
symbols of the same word. This alignment makes the gain repeat:
5m layers need only 19m observed cells. -/
namespace W51.WallFiveReset

open W51.WallCascade

private def gate : Pair := (true,false)
private def mark := [gate,gate,gate,gate,gate]
def prefix := [false,true,false,true,false]
private def suffix := [true,false,true,true,false,false,true,true,false,true,false,true,false,true]
def block := prefix++suffix

private theorem resets_five : ∀ a b c d e : Pair, run block [a,b,c,d,e]=mark := by decide +kernel

def signal : List Pair → List Bool → List Bool
  | [],xs => xs
  | s::ss,xs => signal ss (emit xs s)

private theorem empty_run (xs : List Bool) : run xs []=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem split_layers (xs : List Bool) (a b : List Pair) :
    run xs (a++b)=run xs a++run (signal a xs) b := by
  induction a generalizing xs with
  | nil => simp only [List.nil_append,signal,empty_run]
  | cons s a ih =>
    rw [List.cons_append,peel,peel,signal,ih]

private def wire (s : Pair) : List Bool → List Bool
  | [] => []
  | _::xs => program s xs

private theorem wire_length (s : Pair) (xs : List Bool) : (wire s xs).length=xs.length := by
  have len (v : Pair) (ys : List Bool) : (program v ys).length=ys.length+1 := by
    induction ys generalizing v with
    | nil => rfl
    | cons b ys ih => simp only [program,List.length_cons,ih]
  cases xs with
  | nil => rfl
  | cons x xs => exact len s xs

private theorem wire_sends (s : Pair) (xs : List Bool) (h : xs.headD false=s.2) : emit (wire s xs) s=xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    change a=s.2 at h
    rw [wire,emitted,← h]

def encode : List Pair → List Bool → List Bool
  | [],xs => xs
  | s::ss,xs => wire s (encode ss xs)

private theorem encode_length (ss : List Pair) (xs : List Bool) : (encode ss xs).length=xs.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [encode,wire_length,ih]

private theorem sends_prefixed (xs : List Bool) :
    signal mark (encode mark (prefix++xs))=prefix++xs := by
  let y0 := prefix++xs
  let y1 := wire gate y0
  let y2 := wire gate y1
  let y3 := wire gate y2
  let y4 := wire gate y3
  change emit (emit (emit (emit (emit (wire gate y4) gate) gate) gate) gate) gate=y0
  rw [wire_sends gate y4 (by rfl),wire_sends gate y3 (by rfl),wire_sends gate y2 (by rfl),
    wire_sends gate y1 (by rfl),wire_sends gate y0 (by rfl)]

def word : Nat → List Bool
  | 0 => []
  | m+1 => block++encode mark (word m)

theorem length_word (m : Nat) : (word m).length=19*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [word,List.length_append,encode_length,ih,show block.length=19 by rfl]
    omega

private theorem sends (m : Nat) : signal mark (encode mark (word m))=word m := by
  cases m with
  | zero => rfl
  | succ m => exact sends_prefixed (suffix++encode mark (word m))

private theorem five (a : List Pair) (size : a.length=5) : run block a=mark := by
  cases a with
  | nil => contradiction
  | cons a as =>
    cases as with
    | nil => contradiction
    | cons b bs =>
      cases bs with
      | nil => contradiction
      | cons c cs =>
        cases cs with
        | nil => contradiction
        | cons d ds =>
          cases ds with
          | nil => contradiction
          | cons e es =>
            cases es with
            | nil => exact resets_five a b c d e
            | cons h t => simp at size

private theorem through (m : Nat) (a b : List Pair) (size : a.length=5) :
    run (word (m+1)) (a++b)=run (encode mark (word m)) mark++run (word m) (run (signal a block) b) := by
  rw [word,append_run,split_layers,five a size,split_layers,sends]

theorem closes (m : Nat) (a b : List Pair) (ha : a.length=5*m) (hb : b.length=5*m) :
    run (word m) a=run (word m) b := by
  induction m generalizing a b with
  | zero => cases a <;> cases b <;> simp_all
  | succ m ih =>
    have take (s : List Pair) (len : s.length=5*(m+1)) : (s.take 5).length=5 := by
      simp only [List.length_take,len]
      omega
    have drop (s : List Pair) (len : s.length=5*(m+1)) : (s.drop 5).length=5*m := by
      rw [List.length_drop,len]
      omega
    calc
      run (word (m+1)) a = run (word (m+1)) (a.take 5++a.drop 5) :=
        congrArg _ (List.take_append_drop 5 a).symm
      _ = _ := through m _ _ (take a ha)
      _ = run (encode mark (word m)) mark++run (word m) (run (signal (b.take 5) block) (b.drop 5)) := by
        apply congrArg (List.append _)
        apply ih
        · rw [run_length,drop a ha]
        · rw [run_length,drop b hb]
      _ = run (word (m+1)) (b.take 5++b.drop 5) := (through m _ _ (take b hb)).symm
      _ = run (word (m+1)) b := congrArg _ (List.take_append_drop 5 b)

theorem closes_up_to (m k : Nat) (small : k≤5*m) (a b : List Pair) (ha : a.length=k) (hb : b.length=k) :
    run (word m) a=run (word m) b := by
  let pad := List.replicate (5*m-k) gate
  have size (s : List Pair) (h : s.length=k) : (s++pad).length=5*m := by
    simp only [List.length_append,pad,List.length_replicate,h]
    omega
  have eq := closes m (a++pad) (b++pad) (size a ha) (size b hb)
  rw [split_layers,split_layers] at eq
  exact List.append_inj_left eq (by rw [run_length,run_length,ha,hb])

private def four := [false,true,false,true]
private theorem four_gate : ∀ s : Pair, headRun four s=gate := by decide +kernel

def extra (m : Nat) : Nat → List Bool
  | 0 => word m
  | r+1 => four++wire gate (extra m r)

private theorem begins (m r : Nat) : (extra m r).headD false=false := by
  cases r with
  | zero => cases m <;> rfl
  | succ r => rfl

theorem extra_length (m r : Nat) : (extra m r).length=19*m+4*r := by
  induction r with
  | zero => exact length_word m
  | succ r ih =>
    rw [extra,List.length_append,wire_length,ih,show four.length=4 by rfl]
    omega

private theorem through_extra (m r : Nat) (s : Pair) (ss : List Pair) :
    run (extra m (r+1)) (s::ss)=
      headRun (wire gate (extra m r)) gate::run (extra m r) (run (emit four s) ss) := by
  rw [extra,append_run,peel,four_gate,peel,wire_sends gate (extra m r) (begins m r)]

theorem extra_closes (m r : Nat) (a b : List Pair) (ha : a.length=5*m+r) (hb : b.length=5*m+r) :
    run (extra m r) a=run (extra m r) b := by
  induction r generalizing a b with
  | zero => exact closes m a b ha hb
  | succ r ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        rw [through_extra,through_extra]
        apply congrArg (List.cons _)
        apply ih
        · rw [run_length]
          change a.length+1=5*m+(r+1) at ha
          omega
        · rw [run_length]
          change b.length+1=5*m+(r+1) at hb
          omega

def efficient (k : Nat) := extra (k/5) (k%5)

theorem efficient_length (k : Nat) : (efficient k).length=4*k-k/5 := by
  rw [efficient,extra_length]
  omega

theorem efficient_closes (k : Nat) (a b : List Pair) (ha : a.length=k) (hb : b.length=k) :
    run (efficient k) a=run (efficient k) b := by
  apply extra_closes
  · omega
  · omega

#print axioms split_layers
#print axioms length_word
#print axioms closes
#print axioms closes_up_to
#print axioms efficient_length
#print axioms efficient_closes
end W51.WallFiveReset
