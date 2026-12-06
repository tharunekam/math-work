import W51WallCascade
import W51ForcedHalf

/-! A reset word in a terminal spatial row eliminates all dependence
on the wall histories of the previous k rows beyond that position.
This statement holds for arbitrary spatial support. -/
namespace W51.WallCascadePhysical

open W51.ForcedHalf W51.WallCascade

private def inner (w : Nat → Bool) (X : Nat → Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => w t
  | j+1 => X t j

def tower (w : Nat → Bool) (X : Nat → Nat → Bool) (a j : Nat) : Nat → List Pair
  | 0 => []
  | k+1 => (inner w X (a+k) j,X (a+k) j)::tower w X a j k

theorem tower_length (w X) (a j k : Nat) : (tower w X a j k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tower,List.length_cons,ih]

private theorem undo {w X} (ex : Evolves w X) (t j : Nat) :
    advance (inner w X t j,X t j) (X (t+1) j)=(inner w X t (j+1),X t (j+1)) := by
  have e : X (t+1) j=xor (X t (j+1)) (X t j || inner w X t j) := by
    cases j with
    | zero => exact ex.1 t
    | succ i => exact ex.2 t i
  rw [e]
  change (X t j,xor (xor (X t (j+1)) (X t j || inner w X t j)) (X t j || inner w X t j))=
    (X t j,X t (j+1))
  generalize X t (j+1)=v
  generalize (X t j || inner w X t j)=b
  cases v <;> cases b <;> rfl

theorem advances {w X} (ex : Evolves w X) (a j k : Nat) :
    dispatch (tower w X a j k) (X (a+k) j)=tower w X a (j+1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change advance _ (X (a+(k+1)) j)::dispatch (tower w X a j k) (X (a+k) j)=_
    rw [show a+(k+1)=a+k+1 by omega,undo ex,ih] <;> rfl

def read (y : Nat → Bool) : Nat → Nat → List Bool
  | _,0 => []
  | a,n+1 => y a::read y (a+1) n

theorem scans {w X} (ex : Evolves w X) (a k d n : Nat) :
    run (read (X (a+k)) d n) (tower w X a d k)=tower w X a (d+n) k := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [read,run,advances ex,ih,show d+1+n=d+(n+1) by omega]

private theorem matching (x y : Nat → Bool) (d n : Nat)
    (eq : ∀ i, i<n → x (d+i)=y (d+i)) : read x d n=read y d n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have head : x d=y d := by simpa only [Nat.add_zero] using eq 0 (by omega)
    rw [read,read,head]
    apply congrArg (List.cons _)
    apply ih
    intro i hi
    rw [show d+1+i=d+(i+1) by omega]
    exact eq (i+1) (by omega)

/-- Two evolutions with unrelated driving histories and equal terminal
tails have equal k-row towers beyond any common reset word. -/
theorem tower_agreement_of_reset {w v X Y} (ex : Evolves w X) (ey : Evolves v Y) (a b k d L : Nat) (wordBits : List Bool)
    (closes : ∀ s t : List Pair, s.length=k → t.length=k → run wordBits s=run wordBits t)
    (word : read (X (a+k)) d (L)=wordBits)
    (same : ∀ j, d≤j → X (a+k) j=Y (b+k) j) (h : Nat) :
    tower w X a (d+L+h) k=tower v Y b (d+L+h) k := by
  have readY : read (Y (b+k)) d (L)=wordBits :=
    (matching _ _ d (L) (fun i _ => same (d+i) (by omega))).symm.trans word
  have eq0 := closes (tower w X a d k) (tower v Y b d k)
    (tower_length _ _ _ _ _) (tower_length _ _ _ _ _)
  rw [← word,scans ex] at eq0
  have eqY : run (read (X (a+k)) d (L)) (tower v Y b d k)=tower v Y b (d+L) k := by
    rw [word,← readY,scans ey]
  rw [eqY] at eq0
  induction h with
  | zero => exact eq0
  | succ h ih =>
    rw [show d+L+(h+1)=d+L+h+1 by omega,← advances ex,← advances ey,ih,same _ (by omega)]

theorem tower_agreement {w v X Y} (ex : Evolves w X) (ey : Evolves v Y) (a b k d : Nat)
    (word : read (X (a+k)) d (5*k)=reset k)
    (same : ∀ j, d≤j → X (a+k) j=Y (b+k) j) (h : Nat) :
    tower w X a (d+5*k+h) k=tower v Y b (d+5*k+h) k :=
  tower_agreement_of_reset ex ey a b k d (5*k) (reset k) (synchronizes k) word same h

theorem select_time (w v X Y) (a b j : Nat) (k : Nat)
    (eq : tower w X a j k=tower v Y b j k) (t : Nat) (ht : t<k) :
    X (a+t) j=Y (b+t) j := by
  induction k with
  | zero => omega
  | succ k ih =>
    have parts := List.cons.inj eq
    by_cases top : t=k
    · subst t
      exact congrArg Prod.snd parts.1
    · exact ih parts.2 (by omega)

theorem row_agreement_of_reset {w v X Y} (ex : Evolves w X) (ey : Evolves v Y) (a b k d L : Nat) (wordBits : List Bool)
    (closes : ∀ s t : List Pair, s.length=k → t.length=k → run wordBits s=run wordBits t)
    (word : read (X (a+k)) d (L)=wordBits)
    (same : ∀ j, d≤j → X (a+k) j=Y (b+k) j) (h t : Nat) (ht : t<k) :
    X (a+t) (d+L+h)=Y (b+t) (d+L+h) :=
  select_time _ _ _ _ _ _ _ _ (tower_agreement_of_reset ex ey a b k d L wordBits closes word same h) t ht

/-- Arbitrarily many earlier physical rows agree on the entire
remaining western ray after this linear-sized observed word. -/
theorem row_agreement {w v X Y} (ex : Evolves w X) (ey : Evolves v Y) (a b k d : Nat)
    (word : read (X (a+k)) d (5*k)=reset k)
    (same : ∀ j, d≤j → X (a+k) j=Y (b+k) j) (h t : Nat) (ht : t<k) :
    X (a+t) (d+5*k+h)=Y (b+t) (d+5*k+h) :=
  select_time _ _ _ _ _ _ _ _ (tower_agreement ex ey a b k d word same h) t ht

#print axioms advances
#print axioms scans
#print axioms tower_agreement_of_reset
#print axioms row_agreement_of_reset
#print axioms tower_agreement
#print axioms row_agreement
end W51.WallCascadePhysical
