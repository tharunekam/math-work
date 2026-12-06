import EdgeForcing

namespace Rule30InteriorCenter
open Rule30DyadicAnd (Orbit Law Seed)
open Rule30DyadicEdges (leftSource rightSource response)

def pairs (x : Orbit) (t : Nat) (i : Int) := x t i && x t (i+1)

def inside (x : Orbit) (t : Nat) (i : Int) :=
  if -(t:Int)<i ∧ i<(t:Int)-1 then pairs x t i else false

theorem endpoints (x : Orbit) (seed : Seed x) (law : Law x) (t : Nat) :
    x t (-(t:Int))=true ∧ x t (t:Int)=true := by
  induction t with
  | zero => simp [seed 0]
  | succ t ih =>
    constructor
    · rw [law,Rule30DyadicAnd.exterior x seed law t _ (Or.inl (by omega)),
        Rule30DyadicAnd.exterior x seed law t _ (Or.inl (by omega))]
      rw [show -((t+1:Nat):Int)+1= -(t:Int) by omega,ih.1] <;> rfl
    · rw [law,show ((t+1:Nat):Int)-1=(t:Int) by omega,ih.2,
        Rule30DyadicAnd.exterior x seed law t _ (Or.inr (by omega)),
        Rule30DyadicAnd.exterior x seed law t _ (Or.inr (by omega))] <;> rfl

theorem inner_edges (x : Orbit) (seed : Seed x) (law : Law x) (t : Nat) :
    x t (-(t:Int)+1)=decide (0<t) ∧ x t ((t:Int)-1)=decide (t%2=1) := by
  induction t with
  | zero => exact ⟨by simpa using seed 1,by simpa using seed (-1)⟩
  | succ t ih =>
    constructor
    · rw [show -((t+1:Nat):Int)+1= -(t:Int) by omega,law,
        Rule30DyadicAnd.exterior x seed law t _ (Or.inl (by omega)),(endpoints x seed law t).1]
      simp
    · rw [show ((t+1:Nat):Int)-1=(t:Int) by omega,law,ih.2,(endpoints x seed law t).2]
      by_cases old : t%2=1
      · have h : (t+1)%2≠1 := by omega
        simp [old,h]
      · have h : (t+1)%2=1 := by omega
        simp [old,h]

theorem source_decomposition (x : Orbit) (seed : Seed x) (law : Law x)
    (t : Nat) (i : Int) :
    pairs x t i=((inside x t i ^^ leftSource t i) ^^ rightSource t i) := by
  have edge:=endpoints x seed law t
  have near:=inner_edges x seed law t
  by_cases interior : -(t:Int)<i ∧ i<(t:Int)-1
  · have notl : ¬(0<t ∧ i= -(t:Int)) := by omega
    have notr : ¬(i=(t:Int)-1 ∧ t%2=1) := by omega
    simp [inside,interior,leftSource,rightSource,notl,notr]
  · by_cases l : i= -(t:Int)
    · subst i
      have notr : ¬( -(t:Int)=(t:Int)-1 ∧ t%2=1) := by omega
      simp [pairs,inside,leftSource,rightSource,notr,edge.1,near.1]
    · by_cases r : i=(t:Int)-1
      · subst i
        have plus : (t:Int)-1+1=(t:Int) := by omega
        simp [pairs,inside,leftSource,rightSource,l,plus,edge.2,near.2]
      · have out : i< -(t:Int) ∨ (t:Int)<i+1 := by omega
        rcases out with lo|hi
        · simp [pairs,inside,interior,leftSource,rightSource,l,r,
            Rule30DyadicAnd.exterior x seed law t i (Or.inl lo)]
        · simp [pairs,inside,interior,leftSource,rightSource,l,r,
            Rule30DyadicAnd.exterior x seed law t (i+1) (Or.inr hi)]

/-- Reorder two independent additive source sums. -/
private theorem xor_mix (a b c d e f g h : Bool) :
    ((a ^^ b) ^^ ((c ^^ d) ^^ ((e ^^ f) ^^ (g ^^ h)))) =
      ((a ^^ (c ^^ (e ^^ g))) ^^ (b ^^ (d ^^ (f ^^ h)))) := by
  revert a b c d e f g h
  decide +kernel

theorem response_xor (f g : Orbit) (k t : Nat) (i : Int) :
    response (fun s j=>f s j ^^ g s j) k t i =
      (response f k t i ^^ response g k t i) := by
  induction k generalizing t i with
  | zero => rfl
  | succ k ih =>
    simp only [response,ih]
    exact xor_mix _ _ _ _ _ _ _ _

theorem gate_is_response (x : Orbit) (k t : Nat) (i : Int) :
    Rule30DyadicAnd.gate x k t i=response (pairs x) k t i := by
  induction k generalizing t i with
  | zero => rfl
  | succ k ih => simp only [Rule30DyadicAnd.gate,response,ih]

/-- Exact stationary singleton center identity on every dyadic half including its first sample. -/
theorem center_from_strict_interior (x : Orbit) (seed : Seed x) (law : Law x)
    (k t : Nat) (h : t<2^(k+1)) :
    x (t+2^(k+1)) 0 = ((x t 0 ^^ decide (t=0)) ^^ response (inside x) (k+1) t 0) := by
  rw [Rule30DyadicAnd.center_half x seed law (k+1) t h,gate_is_response]
  have decomp : pairs x = fun s j => (inside x s j ^^ leftSource s j) ^^ rightSource s j :=
    funext fun s=>funext fun j=>source_decomposition x seed law s j
  rw [decomp,response_xor,response_xor,Rule30DyadicEdges.left_response (k+1) t h,
    Rule30DyadicEdges.right_response k t h]
  by_cases zero : t=0
  · have pos : ¬0<t := by omega
    cases a : x t 0 <;> cases b : response (inside x) (k+1) t 0 <;> simp_all
  · have pos : 0<t := by omega
    cases a : x t 0 <;> cases b : response (inside x) (k+1) t 0 <;> simp_all

end Rule30InteriorCenter
#print axioms Rule30InteriorCenter.endpoints
#print axioms Rule30InteriorCenter.inner_edges
#print axioms Rule30InteriorCenter.source_decomposition
#print axioms Rule30InteriorCenter.response_xor
#print axioms Rule30InteriorCenter.gate_is_response
#print axioms Rule30InteriorCenter.center_from_strict_interior
