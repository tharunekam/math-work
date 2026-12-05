import GenericRotationSpectrum

namespace Erdos132.RotationRadialPalettes

open Finset
open Erdos132.GenericRotationSpectrum (signature signatures)
open scoped Classical ComplexConjugate

/-- Distinct ordinary distances of sites to the specified rotation center. -/
noncomputable def levels (A : Finset ℂ) : Finset ℝ := A.image (fun a => ‖a‖)

noncomputable def sumProduct (p : ℝ × ℝ) : ℝ × ℝ := (p.1+p.2,p.1*p.2)

/-- The radial sum and product can be recovered from a realized rotating
signature, even though the order of the two endpoint radii may be lost. -/
noncomputable def radialView (s : ℝ × ℂ) : ℝ × ℝ :=
  (Real.sqrt (s.1+2*‖s.2‖),‖s.2‖)

theorem radial_view (a b : ℂ) :
    radialView (signature (a,b))=sumProduct (‖a‖,‖b‖) := by
  have prod : ‖b*conj a‖=‖a‖*‖b‖ := by rw [norm_mul,Complex.norm_conj,mul_comm]
  change (Real.sqrt (‖a‖^2+‖b‖^2+2*‖b*conj a‖),‖b*conj a‖)=(‖a‖+‖b‖,‖a‖*‖b‖)
  rw [prod,show ‖a‖^2+‖b‖^2+2*(‖a‖*‖b‖)=(‖a‖+‖b‖)^2 by ring,
    Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem radial_image (A B : Finset ℂ) :
    ((levels A ×ˢ levels B).image sumProduct)=(signatures A B).image radialView := by
  ext p
  constructor
  · intro hp
    obtain ⟨⟨r,s⟩,pair,hr⟩ := mem_image.mp hp
    obtain ⟨rA,sB⟩ := mem_product.mp pair
    obtain ⟨a,ha,rfl⟩ := mem_image.mp rA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp sB
    exact mem_image.mpr ⟨signature (a,b),mem_image_of_mem signature (mem_product.mpr ⟨ha,hb⟩),
      (radial_view a b).trans hr⟩
  · intro hp
    obtain ⟨q,hq,val⟩ := mem_image.mp hp
    obtain ⟨⟨a,b⟩,edge,rfl⟩ := mem_image.mp hq
    obtain ⟨ha,hb⟩ := mem_product.mp edge
    exact mem_image.mpr ⟨(‖a‖,‖b‖),mem_product.mpr
      ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩,(radial_view a b).symm.trans val⟩

theorem radial_card (A B : Finset ℂ) :
    ((levels A ×ˢ levels B).image sumProduct).card ≤ (signatures A B).card := by
  rw [radial_image]
  exact card_image_le

theorem sum_product_fiber {p q : ℝ × ℝ} (eq : sumProduct p=sumProduct q) :
    p=q ∨ p=q.swap := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  have total : a+b=c+d := congrArg Prod.fst eq
  have prod : a*b=c*d := congrArg Prod.snd eq
  have zero : (a-c)*(a-d)=0 := by linear_combination a*total-prod
  rcases mul_eq_zero.mp zero with h|h
  · have ac := sub_eq_zero.mp h
    exact Or.inl (Prod.ext ac (by linarith only [total,ac]))
  · have ad := sub_eq_zero.mp h
    exact Or.inr (Prod.ext ad (by change b=c; linarith only [total,ad]))

private noncomputable def oriented (p : ℝ × ℝ) : (ℝ × ℝ) × Bool :=
  (sumProduct p,decide (p.1≤p.2))

private theorem oriented_injective : Function.Injective oriented := by
  intro p q eq
  have same : sumProduct p=sumProduct q := congrArg Prod.fst eq
  rcases sum_product_fiber same with h|h
  · exact h
  · subst p
    obtain ⟨a,b⟩ := q
    have bit : decide (b≤a)=decide (a≤b) := congrArg Prod.snd eq
    rcases lt_trichotomy a b with less|same|greater
    · simp [less.le,not_le_of_gt less] at bit
    · subst b
      rfl
    · simp [greater.le,not_le_of_gt greater] at bit

/-- If the two templates occupy p and q radial levels, one squared-length
signature can account for at most two ordered pairs of radial levels. -/
theorem product_le_twice (A B : Finset ℂ) :
    (levels A).card*(levels B).card ≤ (signatures A B).card*2 := by
  classical
  let T := levels A ×ˢ levels B
  have maps : T.image oriented ⊆ (T.image sumProduct) ×ˢ (univ : Finset Bool) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  calc
    _ = T.card := (card_product _ _).symm
    _ = (T.image oriented).card := (card_image_of_injective T oriented_injective).symm
    _ ≤ ((T.image sumProduct) ×ˢ (univ : Finset Bool)).card := card_le_card maps
    _ = (T.image sumProduct).card*2 := (card_product _ _).trans
      (congrArg (fun k => (T.image sumProduct).card*k) (by decide : (univ : Finset Bool).card=2))
    _ ≤ _ := Nat.mul_le_mul_right 2 (radial_card A B)

/-- If the radial palettes are disjoint, no interchange of endpoints can
identify two pairs of radial levels. Each circle may contain arbitrarily many sites. -/
theorem product_le_of_disjoint (A B : Finset ℂ) (apart : Disjoint (levels A) (levels B)) :
    (levels A).card*(levels B).card ≤ (signatures A B).card := by
  classical
  let T := levels A ×ˢ levels B
  have injective : Set.InjOn sumProduct (T : Set (ℝ × ℝ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    rcases sum_product_fiber eq with same|swapped
    · exact same
    · have ad : a=d := congrArg Prod.fst swapped
      have ha : a∈levels A := (mem_product.mp hab).1
      have hd : d∈levels B := (mem_product.mp hcd).2
      rw [ad] at ha
      exact (disjoint_left.mp apart ha hd).elim
  calc
    _ = T.card := (card_product _ _).symm
    _ = (T.image sumProduct).card := (card_image_of_injOn injective).symm
    _ ≤ _ := radial_card A B

/-- A pair of equal signatures identifies the two endpoint radii up to their order. -/
theorem radii_eq_or_swap {a b c d : ℂ} (same : signature (a,b)=signature (c,d)) :
    (‖a‖,‖b‖)=(‖c‖,‖d‖) ∨ (‖a‖,‖b‖)=(‖d‖,‖c‖) := by
  apply sum_product_fiber
  exact (radial_view a b).symm.trans ((congrArg radialView same).trans (radial_view c d))

/-- One bit which orders the endpoint radii recovers their ordered pair. -/
theorem ordered_radii {a b c d : ℂ} (same : signature (a,b)=signature (c,d))
    (side : decide (‖a‖≤‖b‖)=decide (‖c‖≤‖d‖)) : (‖a‖,‖b‖)=(‖c‖,‖d‖) := by
  apply oriented_injective
  exact Prod.ext ((radial_view a b).symm.trans ((congrArg radialView same).trans (radial_view c d))) side

end Erdos132.RotationRadialPalettes

#print axioms Erdos132.RotationRadialPalettes.radial_image
#print axioms Erdos132.RotationRadialPalettes.sum_product_fiber
#print axioms Erdos132.RotationRadialPalettes.product_le_twice
#print axioms Erdos132.RotationRadialPalettes.product_le_of_disjoint
