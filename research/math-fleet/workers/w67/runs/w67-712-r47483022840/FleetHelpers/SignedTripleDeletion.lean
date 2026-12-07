prelude
import FleetHelpers.WordSampling
import FleetHelpers.UncoveredPair

namespace FleetHelpers.SignedTripleDeletion
open WordSampling

variable {A : Type}

/-- A signed count on the records selected by a predicate. -/
def selected (xs : List A) (p : A → Bool) (w : A → Int) : Int :=
  total xs (fun a => if p a then w a else 0)

def remain (p q r : A → Bool) : A → Bool := fun a => !p a && !q a && !r a
def both (p q : A → Bool) : A → Bool := fun a => p a && q a
def allThree (p q r : A → Bool) : A → Bool := fun a => p a && q a && r a

/-- Inclusion-exclusion for a deletion of three marked vertices, allowing
positive ordinary records and negative hole records in the same list. -/
theorem inclusionExclusion (xs : List A) (p q r : A → Bool) (w : A → Int) :
    selected xs (remain p q r) w =
      total xs w - selected xs p w - selected xs q w - selected xs r w
        + selected xs (both p q) w + selected xs (both p r) w
        + selected xs (both q r) w - selected xs (allThree p q r) w := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if remain p q r a then w a else 0) + selected xs (remain p q r) w = _
    rw [ih]
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp [selected, total, remain, both, allThree, hp, hq, hr] <;> omega

/-- The signed ten-point score comes from the actual thirteen-point record list. -/
theorem scoreSixtyNine (xs : List A) (p q r : A → Bool) (w : A → Int)
    (totalScore : total xs w = 161)
    (vertices : selected xs p w + selected xs q w + selected xs r w = 111)
    (pairs : selected xs (both p q) w + selected xs (both p r) w +
      selected xs (both q r) w = 18)
    (hole : selected xs (allThree p q r) w = -1) :
    selected xs (remain p q r) w = 69 := by
  rw [inclusionExclusion]
  omega

/-- Unweighted incidence counts partition the hole list into deleted and retained holes. -/
theorem countPartition (xs : List A) (p q r : A → Bool) :
    UncoveredPair.countIncidence (fun a => p a || q a || r a) xs +
    UncoveredPair.countIncidence (remain p q r) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp [UncoveredPair.countIncidence, UncoveredPair.bit, remain, hp, hq, hr] at ih ⊢ <;> omega

theorem retainedFour (others : List A) (h : A) (p q r : A → Bool)
    (len : (h :: others).length = 10) (hp : p h = true) (hq : q h = true) (hr : r h = true)
    (dp : UncoveredPair.countIncidence p (h::others) = 2)
    (dq : UncoveredPair.countIncidence q (h::others) = 3)
    (dr : UncoveredPair.countIncidence r (h::others) = 3) :
    4 ≤ UncoveredPair.countIncidence (remain p q r) (h::others) := by
  have removed := UncoveredPair.commonHoleUnion p q r h others hp hq hr dp dq dr
  have parts := countPartition (h::others) p q r
  omega


theorem selectedOnes (xs : List A) (p : A → Bool) :
    selected xs p (fun _ => 1) = (UncoveredPair.countIncidence p xs : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [selected, total, UncoveredPair.countIncidence, UncoveredPair.bit, h] at ih ⊢ <;> omega

def signedCount (ordinary holes : List A) (p : A → Bool) : Int :=
  (UncoveredPair.countIncidence p ordinary : Int) - (UncoveredPair.countIncidence p holes : Int)

theorem signedCounts (ordinary holes : List A) (p q r : A → Bool) :
    signedCount ordinary holes (remain p q r) =
      ((ordinary.length : Int) - (holes.length : Int)) -
      signedCount ordinary holes p - signedCount ordinary holes q - signedCount ordinary holes r +
      signedCount ordinary holes (both p q) + signedCount ordinary holes (both p r) +
      signedCount ordinary holes (both q r) - signedCount ordinary holes (allThree p q r) := by
  have ordinarySum := inclusionExclusion ordinary p q r (fun _ => 1)
  have holeSum := inclusionExclusion holes p q r (fun _ => 1)
  simp only [selectedOnes, WordSampling.total_const, Int.mul_one] at ordinarySum holeSum
  simp only [signedCount]
  omega

/-- Removing a common hole of three regular vertices of hole degrees 2,3,3
leaves at least 73 ordinary triples. All signed quantities are evaluated on
the supplied ordinary and hole lists. -/
theorem createsDenseTen (ordinary : List A) (h : A) (others : List A) (p q r : A → Bool)
    (len : (h :: others).length = 10)
    (score : (ordinary.length : Int) - ((h::others).length : Int) = 161)
    (vertices : signedCount ordinary (h::others) p + signedCount ordinary (h::others) q +
      signedCount ordinary (h::others) r = 111)
    (pairs : signedCount ordinary (h::others) (both p q) + signedCount ordinary (h::others) (both p r) +
      signedCount ordinary (h::others) (both q r) = 18)
    (common : signedCount ordinary (h::others) (allThree p q r) = -1)
    (hp : p h = true) (hq : q h = true) (hr : r h = true)
    (dp : UncoveredPair.countIncidence p (h::others) = 2)
    (dq : UncoveredPair.countIncidence q (h::others) = 3)
    (dr : UncoveredPair.countIncidence r (h::others) = 3) :
    73 ≤ UncoveredPair.countIncidence (remain p q r) ordinary := by
  have balance := signedCounts ordinary (h::others) p q r
  have signed69 : signedCount ordinary (h::others) (remain p q r) = 69 := by omega
  have four := retainedFour others h p q r len hp hq hr dp dq dr
  unfold signedCount at signed69
  omega

end FleetHelpers.SignedTripleDeletion
