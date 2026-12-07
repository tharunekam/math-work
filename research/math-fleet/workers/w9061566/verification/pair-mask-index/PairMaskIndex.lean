import PairMaskRows

/-! One-dimensional site enumeration and affine constants for the certificate decoder. -/

open Finset

namespace Erdos28.PairMask

theorem sumSites_eq_image (N s : ℕ) :
    sumSites N s = (Finset.Icc (s-N) (s/2)).image (fun a : ℕ => (a,s-a)) := by
  classical
  ext ⟨a,b⟩
  simp only [sumSites, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hs⟩,hle⟩
    refine ⟨a,⟨by omega,by omega⟩,?_⟩
    exact Prod.ext rfl (by dsimp; omega)
  · rintro ⟨i,⟨hl,hu⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩

theorem diffSites_eq_image (N h : ℕ) :
    diffSites N h = (Finset.range (N+1-h)).image (fun a : ℕ => (a,a+h)) := by
  classical
  ext ⟨a,b⟩
  simp only [diffSites, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨ha,hb⟩,hd⟩
    refine ⟨a,by omega,?_⟩
    exact Prod.ext rfl (by dsimp; omega)
  · rintro ⟨i,hi,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨⟨by omega,by omega⟩,rfl⟩

theorem sum_reindex (N s : ℕ) (f : Pair → ℤ) :
    (∑ p ∈ sumSites N s, f p) = ∑ a ∈ Finset.Icc (s-N) (s/2), f (a,s-a) := by
  classical
  rw [sumSites_eq_image, Finset.sum_image]
  intro a _ b _ e
  exact congrArg Prod.fst e

theorem difference_reindex (N h : ℕ) (f : Pair → ℤ) :
    (∑ p ∈ diffSites N h, f p) = ∑ a ∈ Finset.range (N+1-h), f (a,a+h) := by
  classical
  rw [diffSites_eq_image, Finset.sum_image]
  intro a _ b _ e
  exact congrArg Prod.fst e

def lowerLinear (T : Finset ℕ) (mask : Pair → Bool) (p : Pair) : ℤ :=
  if p.1 = p.2 then bit T p.1 else
    if mask p then bit T p.1 + bit T p.2 else 0

def lowerCharge (mask : Pair → Bool) (p : Pair) : ℤ :=
  if p.1 = p.2 then 0 else if mask p then 1 else 0

/-- Subtracting the checker’s constant charge reproduces the masked McCormick term. -/
theorem lower_affine (T : Finset ℕ) (P : Finset Pair) (w : Pair → ℤ) (mask : Pair → Bool) :
    (∑ p ∈ P, w p * lowerTerm T mask p) =
    (∑ p ∈ P, w p * lowerLinear T mask p) - ∑ p ∈ P, w p * lowerCharge mask p := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_sub]
  by_cases h : p.1 = p.2 <;> by_cases hm : mask p = true <;>
    simp [lowerTerm, lowerLinear, lowerCharge, h, hm]

end Erdos28.PairMask

