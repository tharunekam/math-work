import SixRootMasks

namespace Erdos132.SixRootMasks

/-- Two charts may name their distances independently. If both label functions are
injective and give the same list of actual distances, their canonical signatures agree. -/
theorem signature_of_observations {α : Type} [DecidableEq α] (a b : List Nat) (x y : Nat → α)
    (left : Function.Injective x) (right : Function.Injective y)
    (same : a.map x=b.map y) : signature a=signature b := by
  have nx : names [] (a.map x)=names [] a := names_map left [] a
  have ny : names [] (b.map y)=names [] b := names_map right [] b
  have canon := congrArg (names ([] : List α)) same
  rw [nx,ny] at canon
  simp only [signature,canon]

def erasureEdges (w i s : Nat) : List Nat :=
  oldEdges w (oldPins i) ++ starDigits (projection s i) 5

def permutedEdges (w : Nat) (v : List Nat) : List Nat :=
  oldEdges w v ++ (List.range 5).map (fun i => Erdos132.ReflectedPattern.digit 6 w
    (v[i]?.getD 0) (v[5]?.getD 0))

/-- Lift a physical seven-site chart from six-site deletion tables whose colors
have independent names. The observed values can be squared distances in any field. -/
theorem lift_from_observed_erasures {α : Type} [DecidableEq α]
    (bank : List Root) (orders : List (List Nat)) (lookup : Nat → Nat)
    (orbits : bank.all (fun a => a.orbitsValid orders lookup)=true)
    (r : Root) (mask : r.correctMask lookup=true) (cover : r.cover=true)
    {s : Nat} (bound : s<4096) (ambient : Nat → α) (ambient_inj : Function.Injective ambient)
    (erasures : ∀ i<6,∃ b∈bank,∃ v∈orders,∃ color : Nat → α, Function.Injective color ∧
      (erasureEdges r.word i s).map ambient=(permutedEdges b.word v).map color) :
    ∃ t∈r.lifts,t.star=s := by
  apply lift_from_erasures bank orders lookup orbits r mask cover bound
  intro i hi
  obtain ⟨b,hb,v,hv,color,inj,eq⟩ := erasures i hi
  exact ⟨b,hb,v,hv,signature_of_observations _ _ _ _ ambient_inj inj eq⟩

end Erdos132.SixRootMasks
#print axioms Erdos132.SixRootMasks.signature_of_observations
#print axioms Erdos132.SixRootMasks.lift_from_observed_erasures
