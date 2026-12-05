import Init

namespace ReflectedFiber

abbrev State := Nat × Nat
def step (p D E F : Nat) (reverse : Bool) (s : State) : State :=
  let f := if reverse then p-F else F
  ((s.1*E+D*s.2*f)%p, (s.1*f+s.2*E)%p)

def walk (p D E F : Nat) (reverse : Bool) (start : State) : Nat → State
  | 0 => start
  | n+1 => step p D E F reverse (walk p D E F reverse start n)

def factorPossible (p a d x : Nat) : Bool :=
  (List.range p).any (fun y => (1+a*x)%p == (d*y*y)%p)

def allowed (p hInv g a b c d : Nat) (s : State) : Bool :=
  let x := ((s.1+p-g)*hInv)%p
  factorPossible p a d x && factorPossible p b d x && factorPossible p c 1 x

theorem stays (p D E F : Nat) (reverse : Bool) (start : State) (cycle : List State)
    (member : start ∈ cycle) (stable : ∀ s ∈ cycle, step p D E F reverse s ∈ cycle) (n : Nat) :
    walk p D E F reverse start n ∈ cycle := by
  induction n with
  | zero => exact member
  | succ n ih => exact stable _ ih

private def cyclea : List State := [(8,0),(32,7),(26,19),(28,34),(13,31),(2,29),(3,16),(22,25),(25,36),(30,4),(30,33),(25,1),(22,12),(3,21),(2,8),(13,6),(28,3),(26,18),(32,30)]
private theorem stablea (reverse:Bool) (s:State) (hs:s∈cyclea) :
    step 37 6 4 24 reverse s ∈ cyclea := by
  simp only [cyclea,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases reverse <;> decide

theorem impossiblea (reverse:Bool) (n:Nat) :
    allowed 37 12 13 21 29 30 13 (walk 37 6 4 24 reverse (8,0) n)=false := by
  have h:=stays 37 6 4 24 reverse (8,0) cyclea (by decide) (stablea reverse) n
  generalize walk 37 6 4 24 reverse (8,0) n=s at h ⊢
  simp only [cyclea,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
#print axioms impossiblea

private def cycleb : List State := [(5,5),(5,6),(0,1),(6,6),(6,5),(0,10)]
private theorem stableb (reverse:Bool) (s:State) (hs:s∈cycleb) :
    step 11 7 6 4 reverse s ∈ cycleb := by
  simp only [cycleb,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> cases reverse <;> decide

theorem impossibleb (reverse:Bool) (n:Nat) :
    allowed 11 9 5 9 7 8 6 (walk 11 7 6 4 reverse (5,5) n)=false := by
  have h:=stays 11 7 6 4 reverse (5,5) cycleb (by decide) (stableb reverse) n
  generalize walk 11 7 6 4 reverse (5,5) n=s at h ⊢
  simp only [cycleb,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
#print axioms impossibleb

private def cyclec : List State := [(5,6),(0,1),(6,6),(6,5),(0,10),(5,5)]
private theorem stablec (reverse:Bool) (s:State) (hs:s∈cyclec) :
    step 11 7 6 4 reverse s ∈ cyclec := by
  simp only [cyclec,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> cases reverse <;> decide

theorem impossiblec (reverse:Bool) (n:Nat) :
    allowed 11 9 5 9 7 8 6 (walk 11 7 6 4 reverse (5,6) n)=false := by
  have h:=stays 11 7 6 4 reverse (5,6) cyclec (by decide) (stablec reverse) n
  generalize walk 11 7 6 4 reverse (5,6) n=s at h ⊢
  simp only [cyclec,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
#print axioms impossiblec

end ReflectedFiber
