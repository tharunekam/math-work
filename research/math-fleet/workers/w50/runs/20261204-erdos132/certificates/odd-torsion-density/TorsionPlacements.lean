import TorsionPrimeMarks
import OddSimilarity

namespace Erdos132.TorsionPlacements

open OddGridAxis OddPlaneTransport MarkedCoreTransfer
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

noncomputable def normalized (S : Finset Plane) (f : Plane→Plane) := complexSites (S.image f)

theorem normalized_card (S : Finset Plane) {f : Plane→Plane} (fi : Function.Injective f) :
    (normalized S f).card=S.card := by
  rw [normalized,complexSites,Finset.card_image_of_injective _ e.symm.injective,
    Finset.card_image_of_injective _ fi]

theorem pull_rare (S : Finset Plane) (f : Plane→Plane) (fi : Function.Injective f)
    {c : ℝ} (cp : 0<c) (scale : ∀x y,dist (f x) (f y)=c*dist x y) :
    (rareDistances (model (normalized S f))).card≤(rareDistances S).card := by
  rw [normalized,model_inverse]
  exact OddSimilarity.pullback S f fi cp scale

theorem many {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) (S : Finset Plane) (f : Plane→Plane)
    (fi : Function.Injective f) {c : ℝ} (cp : 0<c) (scale : ∀x y,dist (f x) (f y)=c*dist x y)
    {B : Finset ℂ} (gridB : B⊆grid q) (inS : B⊆normalized S f) (population : 4≤B.card) :
    B.card^2*(B.card-1)≤2*B.card^2*(rareDistances S).card+32*S.card^2 := by
  have low := TorsionCanonicalDensity.many hz odd cop three gridB inS population
  rw [normalized_card S fi] at low
  exact low.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (pull_rare S f fi cp scale)) _)

theorem enough {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) (S : Finset Plane) (f : Plane→Plane)
    (fi : Function.Injective f) {c : ℝ} (cp : 0<c) (scale : ∀x y,dist (f x) (f y)=c*dist x y)
    {B : Finset ℂ} (gridB : B⊆grid q) (inS : B⊆normalized S f) {j n : ℕ}
    (marks : j≤B.card) (pop : S.card≤n)
    (bound : (j=23 ∧ n=49) ∨ (j=101 ∧ n=359) ∨ (j=1009 ∧ n=11601) ∨
      (q.Prime ∧ ((201≤q ∧ j=101 ∧ n=503) ∨ (2017≤q ∧ j=1009 ∧ n=16127)))) :
    2≤(rareDistances S).card := by
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq marks
  have tG := sub.trans gridB
  have tA := sub.trans inS
  have limit : (normalized S f).card≤n := by rwa [normalized_card S fi]
  apply le_trans ?_ (pull_rare S f fi cp scale)
  rcases bound with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨prime,m⟩
  · exact TorsionCanonicalDensity.twenty_three hz odd cop three tG tA card limit
  · exact TorsionCanonicalDensity.hundred_one hz odd cop three tG tA card limit
  · exact TorsionCanonicalDensity.thousand_nine hz odd cop three tG tA card limit
  · rcases m with ⟨size,rfl,rfl⟩|⟨size,rfl,rfl⟩
    · exact TorsionPrimeMarks.hundred_one prime hz odd cop size tG tA card limit
    · exact TorsionPrimeMarks.thousand_nine prime hz odd cop size tG tA card limit

#print axioms normalized_card
#print axioms pull_rare
#print axioms many
#print axioms enough

end Erdos132.TorsionPlacements
