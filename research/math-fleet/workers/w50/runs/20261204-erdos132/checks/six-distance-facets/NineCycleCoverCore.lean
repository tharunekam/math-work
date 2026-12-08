import Init

namespace Erdos132.NineCycleCover

def gap (key i : Nat) : Nat := (key >>> (2*(i%9)))%4

def admissible (key : Nat) : Bool := (List.range 9).all fun i =>
  decide (gap key i≤gap key (i+1)+1)

def forward (g step : Nat) : Nat :=
  if step=4 then 4 else step-1+(if g<step then 1 else 0)

def hue (key i j : Nat) : Nat :=
  let d := (j+9-i)%9
  if d≤4 then forward (gap key i) d else forward (gap key j) (9-d)

def badWords : List (List Nat) :=
  [[0,0,1,1,2,1,0,2,3,4,0,1,3,3,0],
   [0,0,1,1,2,1,0,3,3,3,0,4,4,0,4],
   [0,0,1,1,2,0,2,3,1,3,2,3,2,4,0],
   [0,0,1,1,2,1,0,3,3,3,0,4,4,1,4],
   [0,0,1,1,0,2,3,3,4,2], [0,0,1,1,0,1,2,2,3,0]]

def field (cert j : Nat) : Nat := (cert >>> (3+4*j))%16

def pairs (n : Nat) (test : Nat → Nat → Bool) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => decide (j≤i) || test i j

def matchBad (raw cert tag : Nat) : Bool :=
  let n := if tag≤4 then 6 else 5
  let k := if tag=6 then 4 else 5
  let word := badWords[tag-1]?.getD []
  let v := field cert
  let c := fun j => field cert (n+j)
  (List.range n).all (fun a => decide (v a<9)) &&
  (List.range k).all (fun a => decide (c a<5)) &&
  pairs k (fun a b => decide (c a≠c b)) &&
  pairs n (fun a b =>
    let j := a*(2*n-1-a)/2+b-a-1
    decide (v a≠v b ∧ hue raw (v a) (v b)=c (word[j]?.getD 5)))

def witness (raw cert : Nat) : Bool :=
  let tag := cert%8
  if tag=0 then
    let a := field cert 0
    let b := field cert 1
    let d := field cert 2
    decide (a<9 ∧ b<9 ∧ a≠b ∧ d<5) &&
      pairs 9 (fun i j => decide (i=a ∨ i=b ∨ j=a ∨ j=b ∨ hue raw i j≠d))
  else decide (tag≤6) && matchBad raw cert tag

def verify (start : Nat) : Nat → List Nat → Bool
  | 0, rows => rows.isEmpty
  | n+1, rows =>
    if admissible start then
      match rows with
      | [] => false
      | code::rest => witness start code && verify (start+1) n rest
    else verify (start+1) n rows

def Works (start count : Nat) : Prop :=
  ∀ raw, start≤raw → raw<start+count → admissible raw=true → ∃ c, witness raw c=true

theorem sound (start count : Nat) (rows : List Nat) (checked : verify start count rows=true) :
    Works start count := by
  induction count generalizing start rows with
  | zero =>
    intro raw lo hi _
    omega
  | succ n ih =>
    intro raw lo hi valid
    by_cases good : admissible start=true
    · cases rows with
      | nil => simp [verify,good] at checked
      | cons c rows =>
        have both : witness start c=true ∧ verify (start+1) n rows=true := by
          simpa [verify,good] using checked
        by_cases eq : raw=start
        · subst raw
          exact ⟨c,both.1⟩
        · exact ih (start+1) rows both.2 raw (by omega) (by omega) valid
    · have bad : admissible start=false := by cases h : admissible start <;> simp_all
      have tail : verify (start+1) n rows=true := by simpa [verify,bad] using checked
      have ne : raw≠start := by
        intro h
        subst raw
        exact good valid
      exact ih (start+1) rows tail raw (by omega) (by omega) valid

theorem join {s a b : Nat} (left : Works s a) (right : Works (s+a) b) : Works s (a+b) := by
  intro r lo hi good
  by_cases h : r<s+a
  · exact left r lo h good
  · exact right r (by omega) (by omega) good

end Erdos132.NineCycleCover
#print axioms Erdos132.NineCycleCover.sound
#print axioms Erdos132.NineCycleCover.join
