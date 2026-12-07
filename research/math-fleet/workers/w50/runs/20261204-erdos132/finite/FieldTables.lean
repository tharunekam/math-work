import FieldSpoke
import FieldQuota

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model RadiusGroup)
open Erdos132.FieldQuota (Root RadiusClass)

/-- A quota group can require a strict metric test only in these rational units. -/
abbrev RationalData (m : Model) (q : Root) (g : RadiusGroup) : Prop :=
  q.palette.length=5 ∧ q.palette.getD 4 0=9 ∧
  m.palette=(q.palette.take 4).map constant ∧
  g.denominator=constant g.denominator.a ∧ g.denominator.a≠0 ∧
  g.numerator=scale 9 g.denominator ∧
  (let (a,b,c) := q.anchor
   FieldSpoke.edge m a b=constant (FieldQuota.edge q a b) ∧
   FieldSpoke.edge m a c=constant (FieldQuota.edge q a c) ∧
   FieldSpoke.edge m b c=constant (FieldQuota.edge q b c))

instance (m : Model) (q : Root) (g : RadiusGroup) : Decidable (RationalData m q g) := by
  unfold RationalData
  rcases q.anchor with ⟨a,b,c⟩
  infer_instance

def pairOK (m : Model) (q : Root) (g : RadiusGroup) (h : RadiusClass) : Bool :=
  g.words.all (fun w => h.stars.contains w) &&
    (h.forbidden.isEmpty || decide (RationalData m q g))

def agree (m : Model) (q : Root) : Bool :=
  decide (m.n=q.size ∧ m.word=q.word) &&
    m.groups.all (fun g => q.groups.any (fun h => pairOK m q g h))

theorem quota_group {m : Model} {q : Root} (compatible : agree m q=true)
    {g : RadiusGroup} (hg : g∈m.groups) :
    ∃ h∈q.groups, (∀ w∈g.words, w∈h.stars) ∧ (h.forbidden≠[] → RationalData m q g) := by
  obtain ⟨_,groups⟩ := Bool.and_eq_true_iff.mp compatible
  obtain ⟨h,hh,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp groups g hg)
  obtain ⟨words,test⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨h,hh,?_,?_⟩
  · intro w hw
    simpa using List.all_eq_true.mp words w hw
  · intro ne
    have empty : h.forbidden.isEmpty=false := by
      cases e : h.forbidden with
      | nil => exact False.elim (ne e)
      | cons p ps => rfl
    rw [empty] at test
    exact of_decide_eq_true test

end Erdos132.FieldTables

#print axioms Erdos132.FieldTables.quota_group
