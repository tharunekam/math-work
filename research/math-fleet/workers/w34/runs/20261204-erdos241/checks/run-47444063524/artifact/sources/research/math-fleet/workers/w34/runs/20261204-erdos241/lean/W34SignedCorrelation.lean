import W34Energy
import W34SignedSupport
import W34SignedFiber

/-!
# The signed-triple autocorrelation

Repartition every ordered six-tuple using the signed value of its first two
positive entries minus its last negative entry. All multiplicities are retained;
no uniqueness assumption on the finite set is required.
-/

open scoped BigOperators

namespace W34SignedCorrelation

open W34Energy W34SignedSupport W34SignedFiber W34Difference

abbrev Triple := (ℕ × ℕ) × ℕ
abbrev Paired := Σ _ : ℤ, Triple × Triple

def overlap (A : Finset ℕ) (t : ℤ) : Finset ℤ :=
  fullSignedImage A ∩ translateSet (fullSignedImage A) t

theorem mem_overlap {A : Finset ℕ} {x t : ℤ} :
    x ∈ overlap A t ↔ x ∈ fullSignedImage A ∧ x - t ∈ fullSignedImage A := by
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hx, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨y, hy, heq⟩
    change y + t = x at heq
    exact ⟨hx, by simpa only [show x - t = y by omega] using hy⟩
  · rintro ⟨hx, hy⟩
    exact Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr
      ⟨x - t, hy, show x - t + t = x by omega⟩⟩

theorem mem_fullSignedImage_iff {A : Finset ℕ} {x : ℤ} :
    x ∈ fullSignedImage A ↔ (tripleFiber A x).Nonempty := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, hv⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hv⟩⟩
  · rintro ⟨p, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpA, hv⟩
    exact Finset.mem_image.mpr ⟨p, hpA, hv⟩

def pairedFiber (A : Finset ℕ) (t : ℤ) : Finset Paired :=
  (overlap A t).sigma (fun x : ℤ => tripleFiber A x ×ˢ tripleFiber A (x - t))

def splitSix (p : Six) : Paired :=
  ⟨(p.2.1.1 : ℤ) + p.2.1.2 - p.1.2,
    ((p.2.1, p.1.2), (p.2.2, p.1.1))⟩

def joinSix (p : Paired) : Six :=
  ⟨(p.2.2.2, p.2.1.2), (p.2.1.1, p.2.2.1)⟩

theorem splitSix_mem {A : Finset ℕ} {t : ℤ} {p : Six}
    (hp : p ∈ sixFiber A t) : splitSix p ∈ pairedFiber A t := by
  rcases p with ⟨⟨f, c⟩, ⟨⟨a, b⟩, ⟨d, e⟩⟩⟩
  rcases mem_sixFiber.mp hp with ⟨hf, hc, ha, hb, hd, he, hv⟩
  change (a : ℤ) + b + f - d - e - c = t at hv
  let x : ℤ := (a : ℤ) + b - c
  have hL : ((a, b), c) ∈ tripleFiber A x :=
    mem_tripleFiber.mpr ⟨ha, hb, hc, rfl⟩
  have hR : ((d, e), f) ∈ tripleFiber A (x - t) := by
    apply mem_tripleFiber.mpr
    refine ⟨hd, he, hf, ?_⟩
    change (d : ℤ) + e - f = (a : ℤ) + b - c - t
    omega
  exact Finset.mem_sigma.mpr
    ⟨mem_overlap.mpr ⟨mem_fullSignedImage_iff.mpr ⟨_, hL⟩,
      mem_fullSignedImage_iff.mpr ⟨_, hR⟩⟩, Finset.mem_product.mpr ⟨hL, hR⟩⟩

theorem joinSix_mem {A : Finset ℕ} {t : ℤ} {p : Paired}
    (hp : p ∈ pairedFiber A t) : joinSix p ∈ sixFiber A t := by
  rcases p with ⟨x, ⟨⟨⟨a, b⟩, c⟩, ⟨⟨d, e⟩, f⟩⟩⟩
  rcases Finset.mem_product.mp (Finset.mem_sigma.mp hp).2 with ⟨hL, hR⟩
  rcases mem_tripleFiber.mp hL with ⟨ha, hb, hc, h₁⟩
  rcases mem_tripleFiber.mp hR with ⟨hd, he, hf, h₂⟩
  change (a : ℤ) + b - c = x at h₁
  change (d : ℤ) + e - f = x - t at h₂
  apply mem_sixFiber.mpr
  refine ⟨hf, hc, ha, hb, hd, he, ?_⟩
  change (a : ℤ) + b + f - d - e - c = t
  omega

theorem card_sixFiber_eq_card_paired (A : Finset ℕ) (t : ℤ) :
    (sixFiber A t).card = (pairedFiber A t).card := by
  apply Finset.card_bij' (fun p _ => splitSix p) (fun p _ => joinSix p)
  · exact fun _ hp => splitSix_mem hp
  · exact fun _ hp => joinSix_mem hp
  · rintro ⟨⟨f, c⟩, ⟨⟨a, b⟩, ⟨d, e⟩⟩⟩ _
    rfl
  · rintro ⟨x, ⟨⟨⟨a, b⟩, c⟩, ⟨⟨d, e⟩, f⟩⟩⟩ hp
    have hL := (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).1
    have hv := (mem_tripleFiber.mp hL).2.2.2
    change (a : ℤ) + b - c = x at hv
    subst x
    rfl

/-- The sixth energy is exactly the autocorrelation of ordered signed fibers. -/
theorem energy6_eq_signed_correlation (A : Finset ℕ) (t : ℤ) :
    energy6 A t = ∑ x ∈ overlap A t,
      (tripleFiber A x).card * (tripleFiber A (x - t)).card := by
  rw [energy6, card_sixFiber_eq_card_paired]
  simp only [pairedFiber, Finset.card_sigma, Finset.card_product]

end W34SignedCorrelation
