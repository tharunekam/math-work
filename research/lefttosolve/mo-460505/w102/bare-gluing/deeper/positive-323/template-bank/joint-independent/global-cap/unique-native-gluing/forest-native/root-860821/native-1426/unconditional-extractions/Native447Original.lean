import NativeVector447
import Native447Capacity
import BareShort1212

open PlaneTranslateCertificate
open PlaneTranslateCertificate.SignedJoinTrace
open PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses

namespace Native447Original

/-- The W102 bare specimen excludes the long signed family on
directions 447, 1168 and 1363 with signed total 1469.  The
statement below gives its canonical direction. All premises are
original incidences, local host geometry, or general plane axioms. -/
theorem signed447_ne_1469 {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (G : NativeVector447.LocalHosts D) (planes : Nat → Plane)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (points : List (Fin 2187)), points.Nodup →
      (∀ x ∈ points, I.member P x) → points.length ≤ 27)
    (native47 : D 47 = 765) (native748 : D 748 = 765)
    (original447 : ∀ v ∈ Native447.obstruction.original, D v.1 = v.2)
    (original1212 : ∀ v ∈ Forest.Bare1212.trace.original, D v.1 = v.2)
    (members : ∀ v ∈ Native447.obstruction.seed, Member I planes v)
    (links : ∀ e ∈ Native447.obstruction.links, Member I planes e.1 ↔ Member I planes e.2) :
    D 447 ≠ 1469 := by
  have nonshort := Forest.Bare1212.short1212_impossible I D C E cover cap original1212
  apply NativeVector447.signed447_ne_1469 D G native47 native748 nonshort
  intro both
  exact Native447.short467_excludes_sum447 I D C E planes original447
    members links (cap (planes 11)) both.2 both.1

end Native447Original

#print axioms Native447Original.signed447_ne_1469
