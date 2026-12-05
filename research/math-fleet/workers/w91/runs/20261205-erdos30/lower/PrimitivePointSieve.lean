import FiniteSieveMoment
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! A split inclusion-exclusion sieve producing an actual primitive point. -/

namespace W91.PrimitivePointSieve

open W91.FiniteSieveMoment

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]

/-- Sieve on the core classes, then remove the union of the tail classes
and the exceptional points. The input estimates involve intersections of
residue classes and contain no count of primitive points. -/
theorem exists_survivor (P T : Finset ι) (bad : ι → Finset α) (exc : Finset α)
    (w : ι → ℝ) (Q E : ℝ)
    (hcore : ∀ B ∈ P.powerset,
      |((B.inf bad).card : ℝ) - Q * ∏ i ∈ B, w i| ≤ E)
    (htail : ∀ p ∈ T, ∀ B ∈ P.powerset,
      |(((B.inf bad) ∩ bad p).card : ℝ) - (Q*w p) * ∏ i ∈ B, w i| ≤ E)
    (hmargin : ((T.card:ℝ)+1) * (2:ℝ)^P.card * E + (exc.card:ℝ) <
      (Q * ∏ i ∈ P, (1-w i)) * (1-∑ i ∈ T, w i)) :
    ∃ a : α, a ∈ (P.inf fun i => (bad i)ᶜ) ∧
      (∀ i ∈ T, a ∉ bad i) ∧ a ∉ exc := by
  classical
  let G := P.inf fun i => (bad i)ᶜ
  let θ := ∏ i ∈ P, (1-w i)
  let R := (2:ℝ)^P.card
  have hwhole : |(G.card:ℝ) - Q*θ| ≤ R*E := by
    simpa [G,θ,R] using sifted_window_error P bad Finset.univ w Q E
      (fun B hB => by simpa using hcore B hB)
  have hlow : Q*θ ≤ (G.card:ℝ) + R*E := by linarith [(abs_le.mp hwhole).1]
  have hpoint (p : ι) (hp : p ∈ T) :
      ((G ∩ bad p).card:ℝ) ≤ (Q*θ)*w p + R*E := by
    have h : |((G ∩ bad p).card:ℝ) - (Q*w p)*θ| ≤ R*E :=
      sifted_window_error P bad (bad p) w (Q*w p) E (htail p hp)
    linarith only [(abs_le.mp h).2]
  have hsum : (∑ p ∈ T, ((G ∩ bad p).card:ℝ)) ≤
      (Q*θ)*(∑ p ∈ T, w p) + (T.card:ℝ)*(R*E) := by
    calc
      _ ≤ ∑ p ∈ T, ((Q*θ)*w p+R*E) := Finset.sum_le_sum hpoint
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  by_contra hnone
  have hsub : G ⊆ (T.biUnion (fun p => G ∩ bad p)) ∪ exc := by
    intro a ha
    by_cases hx : a ∈ exc
    · exact Finset.mem_union_right _ hx
    · by_cases ht : ∃ p ∈ T, a ∈ bad p
      · obtain ⟨p,hp,hb⟩ := ht
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_inter.mpr ⟨ha,hb⟩⟩)
      · exact False.elim (hnone ⟨a,ha,fun p hp hb => ht ⟨p,hp,hb⟩,hx⟩)
  have hcover : G.card ≤ (∑ p ∈ T, (G ∩ bad p).card) + exc.card := by
    calc
      _ ≤ ((T.biUnion (fun p => G ∩ bad p)) ∪ exc).card := Finset.card_le_card hsub
      _ ≤ (T.biUnion (fun p => G ∩ bad p)).card + exc.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right Finset.card_biUnion_le _
  have hcoverR : (G.card:ℝ) ≤ (∑ p ∈ T, ((G ∩ bad p).card:ℝ)) + (exc.card:ℝ) := by
    exact_mod_cast hcover
  change ((T.card:ℝ)+1)*R*E+(exc.card:ℝ) < (Q*θ)*(1-∑ i ∈ T, w i) at hmargin
  linarith only [hmargin,hcoverR,hsum,hlow]

/-- The pth-power class of a cyclic coordinate is detected by divisibility
of its exponent for each p dividing the ambient group order. -/
def divisibleClass (f : α → ℕ) (p : ℕ) : Finset α :=
  Finset.univ.filter fun a => p ∣ f a

/-- An ambient cyclic generator sets the coordinates. The resulting point
has full order, and its parameter lies outside the exceptional set. -/
theorem exists_point_of_order {G : Type*} [Monoid G] (g : G) (m : ℕ) (hm : m ≠ 0)
    (hg : orderOf g = m) (f : α → ℕ) (P T : Finset ℕ)
    (hcover : ∀ p ∈ m.primeFactors, p ∈ P ∨ p ∈ T)
    (exc : Finset α) (Q E : ℝ)
    (hcore : ∀ B ∈ P.powerset, |((B.inf (divisibleClass f)).card:ℝ) -
      Q * ∏ p ∈ B, (p:ℝ)⁻¹| ≤ E)
    (htail : ∀ i ∈ T, ∀ B ∈ P.powerset,
      |(((B.inf (divisibleClass f)) ∩ divisibleClass f i).card:ℝ) -
        (Q*(i:ℝ)⁻¹) * ∏ p ∈ B, (p:ℝ)⁻¹| ≤ E)
    (hmargin : ((T.card:ℝ)+1) * (2:ℝ)^P.card * E + (exc.card:ℝ) <
      (Q * ∏ p ∈ P, (1-(p:ℝ)⁻¹)) * (1-∑ p ∈ T, (p:ℝ)⁻¹)) :
    ∃ a : α, a ∉ exc ∧ orderOf (g^(f a)) = m := by
  obtain ⟨a,ha,ht,hx⟩ := exists_survivor P T (divisibleClass f) exc
    (fun p : ℕ => (p:ℝ)⁻¹) Q E hcore htail hmargin
  have hc : m.Coprime (f a) := by
    by_contra h
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hb : a ∈ divisibleClass f p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    rcases hcover p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩) with hP | hT
    · have hh : a ∈ (divisibleClass f p)ᶜ :=
        (Finset.inf_le (f := fun i => (divisibleClass f i)ᶜ) hP) ha
      exact Finset.mem_compl.mp hh hb
    · exact ht p hT hb
  have hgc : (orderOf g).Coprime (f a) := by rwa [hg]
  exact ⟨a,hx,hgc.orderOf_pow.trans hg⟩

end W91.PrimitivePointSieve
