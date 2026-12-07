import CapAdapter

namespace MO316208Lift

/-- Data needed for one residue class. The complete base path is given in signed relative coordinates. -/
structure RawOrbit where
  t : Int
  extra : Nat
  caps : List Edge
  first : Int
  rest : List Int
deriving Repr

def validB (n : Nat) (e : MO316208Caps.Edge) : Bool :=
  match e with
  | .high _ _ => true
  | .forward u l | .backward l u => decide (0<l ∧ u+l<(n:ℚ))

theorem valid_of_bool (n : Nat) (e : MO316208Caps.Edge) (h : validB n e=true) :
    MO316208Caps.edgeValid n e := by
  cases e with
  | high => trivial
  | forward u l => exact (of_decide_eq_true h : 0<l ∧ u+l<(n:ℚ))
  | backward l u => exact (of_decide_eq_true h : 0<l ∧ u+l<(n:ℚ))

def RawOrbit.check (n : Nat) (d : RawOrbit) : Bool :=
  decide (1≤d.t) && decide (16≤1-d.t+(n:Int)) &&
  d.caps.all (fun e => (word e).isEmpty) &&
  decide ((d.first::d.rest).Perm (intRange (1-d.t) n)) &&
  decide ((walkEdges d.first d.rest).Perm (d.caps ++ bulk (3+d.extra))) &&
  decide ((d.caps.map (constPart d.t)).sum=0) &&
  (poleEdges d.t n d.caps).all (validB n) &&
  MO316208Caps.checkTerms ((poleEdges d.t n d.caps).flatMap MO316208Caps.edgeTerms)

def RawOrbit.checked (n : Nat) (d : RawOrbit) (h : d.check n=true) : CheckedOrbit n := by
  simp only [RawOrbit.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,hs⟩,hc⟩,hd⟩,he⟩,hz⟩,hv⟩,hp⟩ := h
  refine ⟨d.t,d.extra,d.caps,ht,hs,?_,⟨d.first,d.rest,hd,he⟩,hz,?_,hp⟩
  · intro e hem
    exact List.isEmpty_iff.mp (List.all_eq_true.mp hc e hem)
  · intro e hem
    exact valid_of_bool n e (List.all_eq_true.mp hv e hem)

/-- One Boolean check of the supplied raw data for each of 48 residue classes suffices. -/
theorem all_raw {start : Nat}
    (small : ∀ n : Nat, 7<n → n<start → NaturalWitness n)
    (data : Fin 48 → RawOrbit) (verified : ∀ r : Fin 48, (data r).check (start+r.val)=true) :
    ∀ n : Nat, 7<n → NaturalWitness n :=
  all_checked small (fun r => (data r).checked _ (verified r))

def checkPrefix (start : Nat) (seeds : Nat → List Nat) : Bool :=
  (List.range start).all fun n => if 7<n then
    decide ((seeds n).Perm (List.range' 1 n) ∧ naturalSum (seeds n)=0) else true

/-- Two finite Boolean checks cover both the initial exceptions and every periodic orbit. -/
theorem all_finite {start : Nat} (seeds : Nat → List Nat) (data : Fin 48 → RawOrbit)
    (baseCheck : checkPrefix start seeds=true)
    (orbitCheck : (List.finRange 48).all (fun r => (data r).check (start+r.val))=true) :
    ∀ n : Nat, 7<n → NaturalWitness n := by
  apply all_raw (start:=start) _ data
  · intro r
    exact List.all_eq_true.mp orbitCheck r (by simp)
  · intro n hn hs
    have h := List.all_eq_true.mp baseCheck n (List.mem_range.mpr hs)
    rw [if_pos hn] at h
    exact ⟨seeds n,of_decide_eq_true h⟩

#print axioms all_finite
#print axioms RawOrbit.checked
#print axioms all_raw

end MO316208Lift
