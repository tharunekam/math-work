import SixPinRuleCore
import PhysicalWordRestriction

namespace Erdos132.SixPinRules
open Erdos132.PackedSubword (entry singles pairs singles_spec pairs_spec Realizes)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)

def Model (base raw : Nat) : Prop :=
  ∃p : Fin 7 → Plane,∃x : Fin 5 → ℝ,Function.Injective x ∧ (∀c,x c≠0) ∧
    ∀i j,i≠j → sqDist (p i) (p j)=x (Fin.ofNat 5 (hue base raw i j))

private def placement {m n : Nat} (code : Nat)
    (bounds : singles m (fun i=>decide (entry code i<n))=true)
    (apart : pairs m (fun i j=>decide (entry code i≠entry code j))=true) : Fin m ↪ Fin n where
  toFun i:=⟨entry code i,of_decide_eq_true (singles_spec bounds i)⟩
  inj' := by
    intro i j equal
    have same : entry code i=entry code j := congrArg (fun z : Fin n=>z.val) equal
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((of_decide_eq_true (pairs_spec apart h)) same)
    · exact h
    · exact False.elim ((of_decide_eq_true (pairs_spec apart h)) same.symm)

/-- One subchart rules out all assignments of the unused spokes. The equality
on the selected spokes is all that enters the geometric proof. -/
theorem Rule.forces_subchart (r : Rule) [NeZero r.palette] {base raw : Nat}
    (valid : r.valid base=true) (matching : r.matches raw=true)
    (actual : Model base raw) : Realizes r.order r.palette r.word := by
  obtain ⟨p,x,inj,pos,seen⟩:=actual
  obtain ⟨vb,h⟩:=Bool.and_eq_true_iff.mp valid
  obtain ⟨pinned,h⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨va,h⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨cb,h⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨ca,edges⟩:=Bool.and_eq_true_iff.mp h
  let s : Fin r.order ↪ Fin 7:=placement r.sites vb va
  let c : Fin r.palette ↪ Fin 5:=placement r.colors cb ca
  have spoke_agrees (i : Fin r.order) (old : (s i).val≠6) : spoke raw (s i)=spoke r.pad (s i) := by
    have bound: (s i).val<6 := by have hh:=(s i).isLt;omega
    have h:=singles_spec pinned i
    change (decide ((s i).val=6) || r.mask.testBit (s i).val) = true at h
    have chosen : r.mask.testBit (s i).val=true := by simpa [old] using h
    exact matched_at r matching bound chosen
  refine ⟨p ∘ s,x ∘ c,inj.comp c.injective,(fun a=>pos (c a)),?_⟩
  intro i j lt
  have ne := s.injective.ne (ne_of_lt lt)
  have same : hue base raw (s i) (s j)=hue base r.pad (s i) (s j) := by
    by_cases hi : (s i).val=6
    · have hj : (s j).val≠6 := fun eq=>ne (Fin.ext (hi.trans eq.symm))
      simpa [hue,hi] using spoke_agrees j hj
    · by_cases hj : (s j).val=6
      · simpa [hue,hi,hj] using spoke_agrees i hi
      · simp [hue,hi,hj]
  have labels : Fin.ofNat 5 (hue base raw (s i) (s j))=c (colour (k:=r.palette) r.word i j) := by
    apply Fin.ext
    rw [same]
    exact of_decide_eq_true (pairs_spec edges lt)
  change sqDist (p (s i)) (p (s j))=x (c (colour (k:=r.palette) r.word i j))
  rw [seen _ _ ne,labels]

theorem Rule.excludes (r : Rule) [NeZero r.palette] {base raw : Nat}
    (valid : r.valid base=true) (matching : r.matches raw=true)
    (forbidden : ¬Realizes r.order r.palette r.word) : ¬Model base raw :=
  fun actual=>forbidden (r.forces_subchart valid matching actual)

end Erdos132.SixPinRules
#print axioms Erdos132.SixPinRules.Rule.forces_subchart
#print axioms Erdos132.SixPinRules.Rule.excludes
