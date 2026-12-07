module
prelude
public import Init.Core
public section

namespace Erdos132.LocalScaleGluing

universe u v

/-- Once an active anchor spoke has at most one alternative, pairwise
compatibility with that spoke synchronizes all remaining active sites.
Pairs of inactive spokes impose either rigidity or no condition. -/
theorem from_pairs {Parameter : Type u} {Site : Type v} (base : Parameter)
    (point : Site → Parameter → Prop) (pair : Site → Site → Parameter → Prop)
    (active : Site → Prop) (activity : ∀i, active i ∨ ¬active i)
    (restrict : ∀ i j t, pair i j t → point i t ∧ point j t)
    (unique : ∀ i, active i → ∀ s t, point i s → point i t → s ≠ base → t ≠ base → s=t)
    (inactive : ∀ i j, (¬ active i) → (¬ active j) →
      (Exists (fun s => s≠base ∧ pair i j s)) → ∀t,pair i j t)
    (pivot : Exists active) (localPair : ∀ i j, Exists (fun s => s≠base ∧ pair i j s)) :
    Exists (fun s => s≠base ∧ ∀i j,pair i j s) :=
  pivot.elim fun k hk =>
  (localPair k k).elim fun s hs =>
  let pk := (restrict k k s hs.2).1
  let allPoints (i : Site) : point i s :=
    (localPair k i).elim fun t ht =>
    let row := restrict k i t ht.2
    let same := unique k hk t s row.1 pk ht.1 hs.1
    Eq.mp (congrArg (point i) same) row.2
  ⟨s,hs.1,fun i j =>
    (localPair i j).elim fun t ht =>
    let row := restrict i j t ht.2
    (activity i).elim
      (fun ai => Eq.mp (congrArg (pair i j)
        (unique i ai t s row.1 (allPoints i) ht.1 hs.1)) ht.2)
      (fun ni => (activity j).elim
        (fun aj => Eq.mp (congrArg (pair i j)
          (unique j aj t s row.2 (allPoints j) ht.1 hs.1)) ht.2)
        (fun nj => inactive i j ni nj ⟨t,ht⟩ s))⟩

end Erdos132.LocalScaleGluing
#print axioms Erdos132.LocalScaleGluing.from_pairs
