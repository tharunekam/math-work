import W51WallDiagonal

/-! A closed update for the causal-diagonal class. Reading one input
takes a running XOR of the second phase bits. This permits direct
enumeration of the possible equivalence classes without enumerating
the four physical states of every layer. -/
namespace W51.WallDiagonalAutomaton

open W51.WallCascade W51.WallDiagonal

def drive : List Pair → Bool → List Pair
  | [],_ => []
  | p::ps,b =>
    let next := xor b p.2
    (next,next || p.1)::drive ps next

theorem commute (k : Nat) (a : List Pair) (b : Bool) :
    diagonal k (dispatch a b)=drive (diagonal k a) b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    cases a with
    | nil => rfl
    | cons s a =>
      change phase (advance s b)::diagonal k (dispatch (dispatch a s.2) (advance s b).2)=
        phase (advance s b)::drive (diagonal k (dispatch a s.2)) (advance s b).2
      rw [ih]

def follows : List Bool → List Pair → List Pair
  | [],q => q
  | b::bs,q => follows bs (drive q b)

theorem whole_word (xs : List Bool) (k : Nat) (a : List Pair) :
    diagonal k (run xs a)=follows xs (diagonal k a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    change diagonal k (run bs (dispatch a b))=follows bs (drive (diagonal k a) b)
    rw [ih,commute]

def appendHead (q : List Pair) (s : Pair) := phase s::drive q s.2

theorem head (k : Nat) (s : Pair) (a : List Pair) :
    diagonal (k+1) (s::a)=appendHead (diagonal k a) s := by
  change phase s::diagonal k (dispatch a s.2)=phase s::drive (diagonal k a) s.2
  rw [commute]

def choices (q : List Pair) := [appendHead q (false,false),
  appendHead q (true,false),appendHead q (false,true)]

private theorem chosen (q : List Pair) (s : Pair) : appendHead q s∈choices q := by
  rcases s with ⟨l,c⟩
  cases l <;> cases c <;> simp [choices,appendHead,phase]

def catalogue : Nat → List (List Pair)
  | 0 => [[]]
  | k+1 => (catalogue k).flatMap choices

theorem member (k : Nat) (a : List Pair) (size : a.length=k) : diagonal k a∈catalogue k := by
  induction k generalizing a with
  | zero =>
    cases a <;> simp_all [diagonal,catalogue]
  | succ k ih =>
    cases a with
    | nil => simp at size
    | cons s a =>
      rw [head,catalogue]
      apply List.mem_flatMap.mpr
      have len : a.length=k := by change a.length+1=k+1 at size; omega
      exact ⟨diagonal k a,ih a len,chosen (diagonal k a) s⟩

private theorem has_head (q u : List Pair) (member : u∈choices q) :
    ∃ s : Pair, u=appendHead q s := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with e|e|e
  · exact ⟨(false,false),e⟩
  · exact ⟨(true,false),e⟩
  · exact ⟨(false,true),e⟩

theorem realized (k : Nat) (q : List Pair) (inside : q∈catalogue k) :
    ∃ a : List Pair, a.length=k ∧ diagonal k a=q := by
  induction k generalizing q with
  | zero =>
    have e : q=[] := by simpa [catalogue] using inside
    exact ⟨[],rfl,e.symm⟩
  | succ k ih =>
    obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp inside
    obtain ⟨s,rfl⟩ := has_head u q hq
    obtain ⟨a,len,eq⟩ := ih u hu
    refine ⟨s::a,congrArg (fun n : Nat => n+1) len,?_⟩
    rw [head,eq]

#print axioms commute
#print axioms whole_word
#print axioms head
#print axioms member
#print axioms realized
end W51.WallDiagonalAutomaton
