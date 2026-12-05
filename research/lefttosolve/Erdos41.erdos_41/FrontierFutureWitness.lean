module
prelude
public import FrontierFiniteSeed

@[expose] public section
namespace Erdos41.FrontierFutureWitness
open FrontierFiniteSeed FrontierSaturatedWitness FrontierBackwardGreedy

/-- Every finite positive exclusion certificate at x contains a strictly
larger member of P. At least one such certificate exists. -/
def NeedsFuture (P : Nat → Prop) (x : Nat) : Prop :=
  ¬P x ∧ Obstructs (fun a => P a ∧ a≠x) x ∧
  ∀r : List Nat, (∀a∈r,P a ∧ a≠x) → Obstructs (fun a => a∈r) x → ∃a∈r,x<a

private theorem to_earlier {P : Nat → Prop} {x : Nat} {r : List Nat}
    (earlier : ∀a∈r,P a ∧ a<x) (hit : Obstructs (fun a => a∈r) x) : ByEarlier P x := by
  rcases hit with ⟨a,b,c,d,e,ha,hb,hc,hd,he,eq⟩ | ⟨a,c,d,e,ha,hc,hd,he,eq⟩ |
    ⟨c,d,e,hc,hd,he,eq⟩
  · exact Or.inl ⟨a,b,c,d,e,earlier _ ha,earlier _ hb,earlier _ hc,earlier _ hd,earlier _ he,eq⟩
  · exact Or.inr ⟨a,c,d,e,earlier _ ha,earlier _ hc,earlier _ hd,earlier _ he,eq⟩
  · have csmall := (earlier _ hc).2
    have dsmall := (earlier _ hd).2
    have esmall := (earlier _ he).2
    omega

theorem required {P : Nat → Prop} {x : Nat} (absent : ¬P x)
    (positive : Obstructs (fun a => P a ∧ a≠x) x) (no : ¬ByEarlier P x) : NeedsFuture P x := by
  refine ⟨absent,positive,fun r sub hit => Classical.byContradiction (fun none => no (to_earlier ?_ hit))⟩
  intro a ha
  obtain ⟨pa,diff⟩ := sub a ha
  have high : ¬x<a := fun h => none ⟨a,ha,h⟩
  exact ⟨pa,by omega⟩

def FiniteSeedCubic : Prop :=
  ∃(D : Nat) (f : Nat → Nat) (t : Nat) (r : List Nat),
    FrontierPositiveObstructions.Certificate D f ∧ Exact r (fun a => ∃i,f i=a) t ∧
      ∀x,answer t r x=true ↔ ∃i,f i=x

def FutureCubic : Prop :=
  ∃(D : Nat) (f : Nat → Nat), FrontierPositiveObstructions.Certificate D f ∧
    ∀t,∃x,t≤x ∧ NeedsFuture (fun a => ∃i,f i=a) x

/-- Separate cubic witnesses governed by one finite-seed computable rule
from witnesses with unboundedly many genuinely forward exclusions. -/
theorem cubic_iff :
    (∃D : Nat,∀n,FrontierMinimax.numerator (FrontierRationalMinimax.common n) n≤
      D*FrontierRationalMinimax.common n) ↔ FiniteSeedCubic ∨ FutureCubic := by
  rw [FrontierPositiveObstructions.bounded_iff]
  constructor
  · rintro ⟨D,f,cert⟩
    let P := fun a => ∃i,f i=a
    have valid : PrefixTransplant.B3 P := cert.2.2.2.1
    have pos : ∀x,¬P x ↔ Obstructs (fun a => P a ∧ a≠x) x := cert.2.2.2.2.1
    rcases dichotomy P valid with ⟨t,r,initial,decides⟩ | far
    · exact Or.inl ⟨D,f,t,r,cert,initial,decides⟩
    · refine Or.inr ⟨D,f,cert,fun t => ?_⟩
      obtain ⟨x,ge,absent,no⟩ := far t
      exact ⟨x,ge,required absent ((pos x).mp absent) no⟩
  · rintro (⟨D,f,_,_,cert,_,_⟩|⟨D,f,cert,_⟩) <;> exact ⟨D,f,cert⟩

end Erdos41.FrontierFutureWitness
#print axioms Erdos41.FrontierFutureWitness.required
#print axioms Erdos41.FrontierFutureWitness.cubic_iff

