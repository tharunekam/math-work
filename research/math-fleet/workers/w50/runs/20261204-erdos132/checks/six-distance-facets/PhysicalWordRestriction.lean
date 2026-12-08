import ReflectedSubwordSoundness

namespace Erdos132.PackedSubword

open Erdos132.ReflectedPattern (colour checked Certificate)
open Erdos132.PlanarGram (Plane sqDist)

/-- A realized equality word, with actual distinct nonzero squared lengths. -/
def Realizes (n k word : Nat) [NeZero k] : Prop :=
  ∃ p : Fin n → Plane, ∃ x : Fin k → ℝ,
    Function.Injective x ∧ (∀ a,x a≠0) ∧
    ∀i j,i<j → sqDist (p i) (p j)=x (colour (k:=k) word i j)

private def place {m n : Nat} (code : Nat)
    (bounds : singles m (fun i=>decide (entry code i<n))=true)
    (distinct : pairs m (fun i j=>decide (entry code i≠entry code j))=true) : Fin m ↪ Fin n where
  toFun i:=⟨entry code i,of_decide_eq_true (singles_spec bounds i)⟩
  inj' := by
    intro i j equal
    have same : entry code i=entry code j := congrArg (fun r : Fin n=>r.val) equal
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((of_decide_eq_true (pairs_spec distinct h)) same)
    · exact h
    · exact False.elim ((of_decide_eq_true (pairs_spec distinct h)) same.symm)

private theorem swapped {n k : Nat} [NeZero k] (word : Nat) (a b : Fin n) :
    colour (k:=k) word a b=colour (k:=k) word b a := by
  simp only [colour,Erdos132.ReflectedPattern.digit,min_comm a.val b.val,max_comm a.val b.val]

/-- A checked site and hue injection transports actual physical realizability
to the smaller word, independently of which obstruction rules it out. -/
theorem restrict_realization {N K m l outer inner sites colors : Nat} [NeZero K] [NeZero l]
    (embedding : accepts N K m l outer inner sites colors=true) (given : Realizes N K outer) :
    Realizes m l inner := by
  obtain ⟨p,x,inj,pos,seen⟩:=given
  obtain ⟨vb,h⟩:=Bool.and_eq_true_iff.mp embedding
  obtain ⟨cb,h⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨va,h⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨ca,edges⟩:=Bool.and_eq_true_iff.mp h
  let s : Fin m ↪ Fin N:=place sites vb va
  let c : Fin l ↪ Fin K:=place colors cb ca
  refine ⟨p ∘ s,x ∘ c,inj.comp c.injective,(fun i=>pos (c i)),?_⟩
  have any (a b : Fin N) (ab : a≠b) :
      sqDist (p a) (p b)=x (colour (k:=K) outer a b) := by
    rcases lt_or_gt_of_ne ab with less|more
    · exact seen a b less
    · rw [swapped outer a b,←seen b a more]
      exact congrArg (fun r : ℝ=>r^2) (dist_comm _ _)
  intro i j lt
  have lab : colour (k:=K) outer (s i) (s j)=c (colour (k:=l) inner i j) := by
    apply Fin.ext
    exact of_decide_eq_true (pairs_spec edges lt)
  change sqDist (p (s i)) (p (s j))=x (c (colour (k:=l) inner i j))
  rw [any _ _ (s.injective.ne (ne_of_lt lt)),lab]

theorem rejects_larger {N K m l outer inner sites colors : Nat} [NeZero K] [NeZero l]
    (embedding : accepts N K m l outer inner sites colors=true) (bad : ¬Realizes m l inner) :
    ¬Realizes N K outer := fun actual=>bad (restrict_realization embedding actual)

theorem signed_rejects {m k : Nat} [NeZero m] [NeZero k] (width : k≤8) (w : Certificate)
    (valid : checked m k w=true) : ¬Realizes m k w.word := by
  rintro ⟨p,x,inj,pos,seen⟩
  exact Erdos132.ReflectedPattern.excludes width w valid p x inj pos seen

end Erdos132.PackedSubword
#print axioms Erdos132.PackedSubword.restrict_realization
#print axioms Erdos132.PackedSubword.rejects_larger
#print axioms Erdos132.PackedSubword.signed_rejects
