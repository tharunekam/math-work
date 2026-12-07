import SignedJoinTrace
import Root112ThirdCycle

namespace W102.Root112Short890

open PlaneTranslateCertificate
open PlaneTranslateCertificate.SignedJoinTrace

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def bareSigns : List (Nat × Nat) :=
  [(1, 0), (4, 734), (28, 108), (120, 607), (122, 687), (244, 972), (262, 254), (263, 281), (297, 999), (298, 2049), (365, 607), (731, 972), (809, 650), (891, 810), (893, 1055), (930, 1621), (931, 2098), (1133, 349), (1215, 999), (1418, 2108), (1427, 1925), (1455, 1102), (1456, 650)]

private def joins : List Step :=
  [⟨0, 890, 890, 0, 1660⟩,
   ⟨0, 4, 4, 734, 730⟩,
   ⟨1660, 730, 930, 1621, 1538⟩,
   ⟨890, 1538, 891, 810, 809⟩,
   ⟨0, 809, 809, 650, 2145⟩,
   ⟨1660, 2145, 244, 972, 689⟩,
   ⟨730, 2145, 1418, 2108, 1537⟩,
   ⟨1538, 2145, 365, 607, 1661⟩,
   ⟨730, 689, 1133, 349, 2173⟩,
   ⟨1538, 689, 1455, 1102, 2154⟩,
   ⟨890, 1537, 893, 1055, 1052⟩,
   ⟨1660, 1537, 120, 607, 2147⟩,
   ⟨1538, 1537, 1, 0, 1536⟩,
   ⟨809, 1537, 731, 972, 1050⟩,
   ⟨689, 1537, 1456, 650, 731⟩,
   ⟨1660, 1661, 1, 0, 1659⟩,
   ⟨730, 1661, 931, 2098, 2149⟩,
   ⟨689, 1661, 1215, 999, 2174⟩,
   ⟨1537, 1661, 122, 687, 1983⟩,
   ⟨1660, 2173, 297, 999, 688⟩,
   ⟨2145, 2173, 28, 108, 1985⟩,
   ⟨1661, 2173, 298, 2049, 729⟩,
   ⟨1660, 2154, 262, 254, 2146⟩,
   ⟨730, 2154, 1427, 1925, 1984⟩,
   ⟨1661, 2154, 263, 281, 2172⟩]

private def endPoints : List (Fin 2187) :=
  [2172, 1984, 2146, 729, 1985, 688, 1983, 2174, 2149, 1659, 731, 1050, 1536, 2147, 1052, 2154, 2173, 1661, 1537, 689, 2145, 809, 1538, 730, 1660, 0, 890, 4]

/-- The 23 original signed facts listed above already disallow a short 890.
The 0,890,4 trace uses a plane containing those three points and capacity 27. -/
theorem bare_nonshort_890 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ p ∈ ls, I.member P p) → ls.length ≤ 27)
    (original : Facts (fun a : Nat × Nat => D a.1 = a.2) bareSigns) :
    D 890 ≠ 0 := by
  intro h890
  obtain ⟨P, h0, h890m, h4⟩ := cover 0 890 4
  have initial : Facts (I.member P) ([0, 890, 4] : List (Fin 2187)) :=
    ⟨h0, h890m, h4, True.intro⟩
  have signs : Facts (fun a : Nat × Nat => D a.1 = a.2) ((890, 0) :: bareSigns) :=
    ⟨h890, original⟩
  exact capacity_contradiction I D C P 27 (cap P) ((890, 0) :: bareSigns)
    joins [0, 890, 4] endPoints signs initial (by decide) (by decide) (by decide)

/-- Combining the original-coordinate contradiction with the three-cycle
exhaustion identifies four short entries required by the signed pencil. -/
theorem four_shorts_from_original_signs {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ p ∈ ls, I.member P p) → ls.length ≤ 27)
    (original : Facts (fun a : Nat × Nat => D a.1 = a.2) bareSigns)
    (cycle : ∃ i : Fin 6, Root112ThirdCycle.agrees D i) :
    D 755 = 0 ∧ D 778 = 0 ∧ D 909 = 0 ∧ D 967 = 0 := by
  exact Root112ThirdCycle.root_forces_four_shorts cycle (bare_nonshort_890 I D C cover cap original)

end W102.Root112Short890
