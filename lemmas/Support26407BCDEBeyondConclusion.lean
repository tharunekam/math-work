prelude
import Support26407BCDEFullChain
import Support26407BCDEBeyondTriple
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondConclusion
open Support26407PredecessorForcing Support26407PackingMass
open Support26407BCDEBeyondSecond Repeated41TailRows

/-- All three pairs exceed the Euler budget upon adjoining them to the 34-prime core. -/
theorem pairwise_exclusion {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEFullChain.core ⊆ V) :
    ¬(92594535421 ∈ V ∧ 137437872127 ∈ V) ∧
    ¬(92594535421 ∈ V ∧ 225618225631 ∈ V) ∧
    ¬(137437872127 ∈ V ∧ 225618225631 ∈ V) := by
  let C := Support26407BCDEFullChain.core
  have contradiction {a b : Nat} (members : a ∈ V ∧ b ∈ V)
      (distinct : (C ++ [a,b]).Nodup)
      (overshoot : 2 * (C ++ [a,b]).prod < Repeated41TailEulerOvershoot.numerator (C ++ [a,b])) :
      False := by
    have floor_pos : 0 < exceptionalFloor := by decide +kernel
    exact Repeated41TailEulerOvershoot.excess (Nat.lt_of_lt_of_le floor_pos h.binaryFloor)
      (Nat.lt_of_lt_of_le floor_pos h.otherFloor) V (C ++ [a,b])
      (fun p hp => Nat.lt_trans Nat.zero_lt_one (h.ordinary p hp).1.1) distinct
      (add_known (add_known known members.1) members.2) overshoot h.balance
  exact ⟨fun both => contradiction both (by decide +kernel) (by decide +kernel),
    fun both => contradiction both (by decide +kernel) (by decide +kernel),
    fun both => contradiction both (by decide +kernel) (by decide +kernel)⟩

/-- Each of the three disjoint alternatives records the absence of the other two. -/
theorem exactly_one {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEFullChain.core ⊆ V) :
    (92594535421 ∈ V ∧ 137437872127 ∉ V ∧ 225618225631 ∉ V) ∨
    (92594535421 ∉ V ∧ 137437872127 ∈ V ∧ 225618225631 ∉ V) ∨
    (92594535421 ∉ V ∧ 137437872127 ∉ V ∧ 225618225631 ∈ V) := by
  obtain ⟨pq,pr,qr⟩ := pairwise_exclusion h known
  rcases Support26407BCDEBeyondTriple.alternative h known with p | q | r
  · exact Or.inl ⟨p,fun q => pq ⟨p,q⟩,fun r => pr ⟨p,r⟩⟩
  · exact Or.inr (Or.inl ⟨fun p => pq ⟨p,q⟩,q,fun r => qr ⟨q,r⟩⟩)
  · exact Or.inr (Or.inr ⟨fun p => pr ⟨p,r⟩,fun q => qr ⟨q,r⟩,r⟩)

/-- Every support entry outside the 35 selected entries exceeds the floor,
and at least one such further ordinary prime exists. -/
def further (V : List Nat) (p floor : Nat) : Prop :=
  (∀ q ∈ V, q ∉ enlarged p → floor < q) ∧
  ∃ q ∈ V, q ∉ enlarged p ∧ PrimeDivisors q ∧ floor < q

private theorem further_of_selected {V : List Nat} {u v seed p : Nat} (h : Support V u v seed)
    (known : Support26407BCDEFullChain.core ⊆ V)
    (choice : p ∈ alternatives) (member : p ∈ V) : further V p (cutoff p) := by
  obtain ⟨q,qv,fresh,prime,bound,_⟩ := exists_after h known choice member
  exact ⟨fun z zv hz => outside_bound h known choice member zv hz, q,qv,fresh,prime,bound⟩

/-- The length bound and exact conditional floors from the known core. -/
theorem from_core {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEFullChain.core ⊆ V) :
    36 ≤ V.length ∧
    ((92594535421 ∈ V ∧ 137437872127 ∉ V ∧ 225618225631 ∉ V ∧
        further V 92594535421 1496822541061) ∨
     (92594535421 ∉ V ∧ 137437872127 ∈ V ∧ 225618225631 ∉ V ∧
        further V 137437872127 238558700786) ∨
     (92594535421 ∉ V ∧ 137437872127 ∉ V ∧ 225618225631 ∈ V ∧
        further V 225618225631 142134506268)) := by
  refine ⟨support_length h known (Support26407BCDEBeyondTriple.alternative h known), ?_⟩
  obtain ⟨fp,fq,fr⟩ := exact_cutoffs
  rcases exactly_one h known with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩
  · exact Or.inl ⟨p,q,r,fp ▸ further_of_selected h known (by decide) p⟩
  · exact Or.inr (Or.inl ⟨p,q,r,fq ▸ further_of_selected h known (by decide) q⟩)
  · exact Or.inr (Or.inr ⟨p,q,r,fr ▸ further_of_selected h known (by decide) r⟩)

/-- The original short Y list and the absence of 10747903 suffice for the
36-entry bound, unique alternative, and its strict bound on every further prime. -/
theorem from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V) (absent : 10747903 ∉ V) :
    36 ≤ V.length ∧
    ((92594535421 ∈ V ∧ 137437872127 ∉ V ∧ 225618225631 ∉ V ∧
        further V 92594535421 1496822541061) ∨
     (92594535421 ∉ V ∧ 137437872127 ∈ V ∧ 225618225631 ∉ V ∧
        further V 137437872127 238558700786) ∨
     (92594535421 ∉ V ∧ 137437872127 ∉ V ∧ 225618225631 ∈ V ∧
        further V 225618225631 142134506268)) :=
  from_core h (Support26407BCDEFullChain.from_initial h initial absent).1

#print axioms pairwise_exclusion
#print axioms exactly_one
#print axioms from_core
#print axioms from_initial
end Support26407BCDEBeyondConclusion
