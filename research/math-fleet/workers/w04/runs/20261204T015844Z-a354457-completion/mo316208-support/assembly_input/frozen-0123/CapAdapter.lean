import ObjectiveCore
import CapPoles

namespace MO316208Lift

/-- Convert a relative cap edge at base n to its high/low endpoint description.
Two fixed ends instead contribute one constant rational. -/
def poleEdge (t : Int) (n : Nat) (e : Edge) : Option MO316208Caps.Edge :=
  let x : ℚ := (t:ℚ)+(e.1:ℚ)
  let y : ℚ := (t:ℚ)+(e.2:ℚ)
  if e.1<threshold e.1 then
    if e.2<threshold e.2 then none else some (.backward x ((n:ℚ)-y))
  else
    if e.2<threshold e.2 then some (.forward ((n:ℚ)-x) y)
    else some (.high ((n:ℚ)-x) ((n:ℚ)-y))

def constPart (t : Int) (e : Edge) : ℚ :=
  if e.1<threshold e.1 ∧ e.2<threshold e.2 then relCost t e else 0

def poleEdges (t : Int) (n : Nat) (caps : List Edge) : List MO316208Caps.Edge :=
  caps.filterMap (poleEdge t n)

theorem relocated_edge_cost (t : Int) (n i : Nat) (e : Edge) :
    relCost t (onEdge (moveN i) e) = constPart t e +
      ((poleEdge t n e).map (MO316208Caps.edgeCost ((n:ℚ)+48*(i:ℚ)))).getD 0 := by
  obtain ⟨x,y⟩:=e
  by_cases hx : x<threshold x <;> by_cases hy : y<threshold y <;>
    simp [onEdge,moveN,relCost,constPart,poleEdge,hx,hy,MO316208Caps.edgeCost] <;>
    congr 1 <;> ring

theorem relocated_cap_cost (t : Int) (n i : Nat) (caps : List Edge) :
    ((capsAt caps i).map (relCost t)).sum = (caps.map (constPart t)).sum +
      ((poleEdges t n caps).map (MO316208Caps.edgeCost ((n:ℚ)+48*(i:ℚ)))).sum := by
  induction caps with
  | nil => simp [capsAt,poleEdges]
  | cons e es ih =>
    change relCost t (onEdge (moveN i) e) + ((capsAt es i).map (relCost t)).sum =
      (constPart t e + (es.map (constPart t)).sum) +
      ((poleEdges t n (e::es)).map (MO316208Caps.edgeCost ((n:ℚ)+48*(i:ℚ)))).sum
    rw [relocated_edge_cost,ih]
    cases h : poleEdge t n e <;> simp [poleEdges,h] <;> ring

theorem validity_monotone (q r : ℚ) (e : MO316208Caps.Edge) (h : q≤r)
    (v : MO316208Caps.edgeValid q e) : MO316208Caps.edgeValid r e := by
  cases e with
  | high => trivial
  | forward u l => exact ⟨v.1,lt_of_lt_of_le v.2 h⟩
  | backward l u => exact ⟨v.1,lt_of_lt_of_le v.2 h⟩

theorem capCost_of_checks (t : Int) (n : Nat) (caps : List Edge)
    (fixedZero : (caps.map (constPart t)).sum=0)
    (valid : ∀ e∈poleEdges t n caps, MO316208Caps.edgeValid n e)
    (poles : MO316208Caps.checkTerms ((poleEdges t n caps).flatMap MO316208Caps.edgeTerms)=true)
    (i : Nat) : ((capsAt caps i).map (relCost t)).sum=0 := by
  rw [relocated_cap_cost t n i caps, fixedZero, zero_add]
  apply MO316208Caps.cap_zero_of_check _ _ _ poles
  intro e he
  exact validity_monotone n _ e (le_add_of_nonneg_right (by positivity)) (valid e he)

/-- All arithmetic fields now concern the single base graph and a finite residue table. -/
structure CheckedOrbit (n : Nat) where
  t : Int
  extra : Nat
  caps : List Edge
  phaseBound : 1≤t
  sizeBound : 16≤1-t+(n:Int)
  seamFree : ∀ e∈caps, word e=[]
  base : CappedPath (1-t) n extra caps
  fixedZero : (caps.map (constPart t)).sum=0
  valid : ∀ e∈poleEdges t n caps, MO316208Caps.edgeValid n e
  poles : MO316208Caps.checkTerms ((poleEdges t n caps).flatMap MO316208Caps.edgeTerms)=true

def CheckedOrbit.toOrbit {n : Nat} (orbit : CheckedOrbit n) : OrbitCertificate n :=
  ⟨orbit.t,orbit.extra,orbit.caps,orbit.phaseBound,orbit.sizeBound,orbit.seamFree,
    orbit.base,capCost_of_checks _ _ _ orbit.fixedZero orbit.valid orbit.poles⟩

theorem all_checked {start : Nat}
    (small : ∀ n : Nat, 7<n → n<start → NaturalWitness n)
    (orbits : ∀ r : Fin 48, CheckedOrbit (start+r.val)) :
    ∀ n : Nat, 7<n → NaturalWitness n :=
  all_witnesses small (fun r => (orbits r).toOrbit)

#print axioms relocated_cap_cost
#print axioms capCost_of_checks
#print axioms all_checked

end MO316208Lift
