import PinReducer
import PhysicalWordRestriction

namespace Erdos132.PinReducer

open Erdos132.PackedSubword (entry singles pairs singles_spec pairs_spec Realizes)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Erdos132.SixPinRules (Rule spoke)

def Model (n base raw : Nat) : Prop :=
  ∃p : Fin (n+1) → Plane,∃x : Fin 5 → ℝ,Function.Injective x ∧ (∀c,x c≠0) ∧
    ∀i j,i≠j → sqDist (p i) (p j)=x (Fin.ofNat 5 (edgeHue n base raw i j))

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


theorem realizes_rule {n base raw : Nat} (r : Rule) [NeZero r.palette]
    (okay : checkedRule n base r=true) (matchWord : conforms n r raw=true) (actual : Model n base raw) :
    Realizes r.order r.palette r.word := by
  obtain ⟨p,x,inj,pos,seen⟩:=actual
  obtain ⟨vb,h⟩:=Bool.and_eq_true_iff.mp okay
  obtain ⟨which,h⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨va,h⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨cb,h⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨ca,edges⟩:=Bool.and_eq_true_iff.mp h
  let s : Fin r.order ↪ Fin (n+1):=placement r.sites vb va
  let c : Fin r.palette ↪ Fin 5:=placement r.colors cb ca
  have onStar (i : Fin r.order) (old : (s i).val≠n) : spoke raw (s i)=spoke r.pad (s i) := by
    have bound : (s i).val<n := by have ub:=(s i).isLt;omega
    have chosen:=singles_spec which i
    change decide ((s i).val=n) || r.mask.testBit (s i).val=true at chosen
    exact at_pin r matchWord bound (by simpa [old] using chosen)
  refine ⟨p ∘ s,x ∘ c,inj.comp c.injective,fun u=>pos (c u),?_⟩
  intro i j lt
  have ne:=s.injective.ne (ne_of_lt lt)
  have same : edgeHue n base raw (s i) (s j)=edgeHue n base r.pad (s i) (s j) := by
    by_cases hi : (s i).val=n
    · have hj : (s j).val≠n := fun eq=>ne (Fin.ext (hi.trans eq.symm))
      simpa [edgeHue,hi] using onStar j hj
    · by_cases hj : (s j).val=n
      · simpa [edgeHue,hi,hj] using onStar i hi
      · simp [edgeHue,hi,hj]
  have eq : Fin.ofNat 5 (edgeHue n base raw (s i) (s j))=c (colour (k:=r.palette) r.word i j) := by
    apply Fin.ext
    rw [same]
    exact of_decide_eq_true (pairs_spec edges lt)
  change sqDist (p (s i)) (p (s j))=x (c (colour (k:=r.palette) r.word i j))
  rw [seen _ _ ne,eq]

theorem retain {b : Bank} (valid : b.checked=true) (covered : b.exhausts=true)
    (denied : ∀g∈b.columns,∀r∈g.rules,∀ [NeZero r.palette],¬Realizes r.order r.palette r.word)
    {s : Nat} (small : s<5^b.n) (light : b.light s=true) (actual : Model b.n b.base s) : s∈b.kept := by
  rcases alternatives valid covered small light with yes|no
  · exact yes
  · obtain ⟨g,hg,r,hr,positive,checked,fits⟩:=no
    letI : NeZero r.palette:=⟨Nat.ne_of_gt positive⟩
    exact False.elim (denied g hg r hr (realizes_rule r checked fits actual))

end Erdos132.PinReducer
#print axioms Erdos132.PinReducer.realizes_rule
#print axioms Erdos132.PinReducer.retain
