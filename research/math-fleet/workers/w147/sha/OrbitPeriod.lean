import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import BSDResearch.FiniteCocycleOrbit

namespace BSDResearch

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- The additive map whose image consists of the principal cochains. -/
def principalMap (action : G → A →+ A) : A →+ (G → A) where
  toFun P g := action g P - P
  map_zero' := by ext g; simp
  map_add' P Q := by ext g; simp only [map_add, Pi.add_apply]; abel

/-- Taking the quotient of all cochains also identifies cohomologous cocycles. -/
abbrev cochainClass (action : G → A →+ A) :=
  QuotientAddGroup.mk' (principalMap action).range

noncomputable def period (action : G → A →+ A) (c : G → A) : ℕ :=
  addOrderOf (cochainClass action c)

theorem period_dvd_iff (action : G → A →+ A) (c : G → A) (n : ℕ) :
    period action c ∣ n ↔
      ∃ P : A, ∀ g, n • c g = action g P - P := by
  rw [period, addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
  change ((n • c : G → A) : (G → A) ⧸ (principalMap action).range) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, fun g => (congrFun hP g).symm⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, funext fun g => (hP g).symm⟩

theorem period_eq_of_principal_difference (action : G → A →+ A) (c d : G → A)
    (P : A) (h : ∀ g, c g - d g = action g P - P) :
    period action c = period action d := by
  have equal : cochainClass action c = cochainClass action d := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨P, funext fun g => (h g).symm⟩
  exact congrArg addOrderOf equal

/-- The period divides the image size of every equivalent finite-image cocycle. -/
theorem period_dvd_equivalent_image
    (action : G → A →+ A) (c d : G → A)
    (P : A) (equiv : ∀ g, c g - d g = action g P - P)
    (law : ∀ g h, d (g * h) = d g + action g (d h)) (fin : (Set.range d).Finite) :
    period action c ∣ Nat.card (Set.range d) := by
  rw [period_eq_of_principal_difference action c d P equiv]
  exact (period_dvd_iff action d _).2 (finiteRange_annihilator action d law fin).2

/-- The pointwise coboundary can be recovered from two coprime annihilators. -/
theorem principal_of_coprime_annihilators (action : G → A →+ A) (c : G → A)
    (m n : ℕ) (coprime : m.Coprime n)
    (hm : ∃ P : A, ∀ g, m • c g = action g P - P)
    (hn : ∃ P : A, ∀ g, n • c g = action g P - P) :
    ∃ P : A, ∀ g, c g = action g P - P := by
  have hdiv : period action c ∣ m.gcd n :=
    Nat.dvd_gcd ((period_dvd_iff action c m).2 hm) ((period_dvd_iff action c n).2 hn)
  rw [coprime.gcd_eq_one] at hdiv
  obtain ⟨P, hP⟩ := (period_dvd_iff action c 1).1 hdiv
  exact ⟨P, fun g => by simpa using hP g⟩

end BSDResearch

#print axioms BSDResearch.period_dvd_equivalent_image
#print axioms BSDResearch.principal_of_coprime_annihilators
