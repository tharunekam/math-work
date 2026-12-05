import RotationRadialPalettes

namespace Erdos132.RadialOccupancy

open Finset Erdos132.RotationRadialPalettes
open Erdos132.GenericRotationSpectrum (signature signatures)
open scoped Classical ComplexConjugate

private noncomputable def representative {B : Finset ℂ} (r : ↥(levels B)) : ℂ :=
  (mem_image.mp r.property).choose

private theorem represents {B : Finset ℂ} (r : ↥(levels B)) :
    representative r∈B ∧ ‖representative r‖=r.val :=
  (mem_image.mp r.property).choose_spec

private noncomputable def key {B : Finset ℂ} (x : ℂ × ↥(levels B)) : ℝ × ℂ :=
  signature (x.1,representative x.2)

private noncomputable def tagged {B : Finset ℂ} (x : ℂ × ↥(levels B)) : (ℝ × ℂ) × Bool :=
  (key x,decide (‖x.1‖≤‖representative x.2‖))

private theorem key_mem {A B : Finset ℂ} {x : ℂ × ↥(levels B)}
    (hx : x∈A ×ˢ (levels B).attach) : key x∈signatures A B :=
  mem_image_of_mem signature (mem_product.mpr ⟨(mem_product.mp hx).1,(represents x.2).1⟩)

private theorem recover {B : Finset ℂ} (nonzero : ∀ b∈B,b≠0) {x y : ℂ × ↥(levels B)}
    (same : key x=key y) (norms : ‖representative x.2‖=‖representative y.2‖) : x=y := by
  obtain ⟨a,r⟩ := x
  obtain ⟨c,s⟩ := y
  have rs : r=s := Subtype.ext ((represents r).2.symm.trans (norms.trans (represents s).2))
  subst s
  have coeff : representative r*conj a=representative r*conj c := congrArg Prod.snd same
  have ac := mul_left_cancel₀ (nonzero _ (represents r).1) coeff
  exact Prod.ext (by simpa using congrArg (fun z : ℂ => conj z) ac) rfl

/-- Every site of the first template can be paired with one representative
of every nonzero radial level of the second template. Equal signatures on
these edges have multiplicity at most two, regardless of all other occupancies. -/
theorem sites_times_levels (A B : Finset ℂ) (nonzero : ∀ b∈B,b≠0) :
    A.card*(levels B).card ≤ (signatures A B).card*2 := by
  classical
  let T := A ×ˢ (levels B).attach
  have inj : Set.InjOn (@tagged B) (T : Set (ℂ × ↥(levels B))) := by
    intro x _ y _ same
    have equal : key x=key y := congrArg Prod.fst same
    have ordered := ordered_radii (a:=x.1) (b:=representative x.2) (c:=y.1)
      (d:=representative y.2) equal (congrArg Prod.snd same)
    exact recover nonzero equal (congrArg Prod.snd ordered)
  have maps : T.image (@tagged B) ⊆ (signatures A B) ×ˢ (univ : Finset Bool) := by
    intro z member
    obtain ⟨x,hx,rfl⟩ := mem_image.mp member
    exact mem_product.mpr ⟨key_mem hx,mem_univ _⟩
  calc
    _ = T.card := by simp only [T,card_product,card_attach]
    _ = (T.image (@tagged B)).card := (card_image_of_injOn inj).symm
    _ ≤ ((signatures A B) ×ˢ (univ : Finset Bool)).card := card_le_card maps
    _ = (signatures A B).card*2 := (card_product _ _).trans
      (congrArg (fun k => (signatures A B).card*k) (by decide : (univ : Finset Bool).card=2))

/-- Disjoint radial palettes remove the twofold ambiguity. -/
theorem sites_times_levels_disjoint (A B : Finset ℂ) (nonzero : ∀ b∈B,b≠0)
    (apart : Disjoint (levels A) (levels B)) : A.card*(levels B).card ≤ (signatures A B).card := by
  classical
  let T := A ×ˢ (levels B).attach
  have inj : Set.InjOn (@key B) (T : Set (ℂ × ↥(levels B))) := by
    intro x hx y _ same
    rcases radii_eq_or_swap (a:=x.1) (b:=representative x.2) (c:=y.1)
      (d:=representative y.2) same with direct|swap
    · exact recover nonzero same (congrArg Prod.snd direct)
    · have bad : ‖x.1‖=‖representative y.2‖ := congrArg Prod.fst swap
      have inA : ‖x.1‖∈levels A := mem_image_of_mem _ (mem_product.mp hx).1
      have inB : ‖representative y.2‖∈levels B := mem_image_of_mem _ (represents y.2).1
      rw [bad] at inA
      exact (disjoint_left.mp apart inA inB).elim
  have maps : T.image (@key B) ⊆ signatures A B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact key_mem hx
  have lower := card_le_card maps
  rw [card_image_of_injOn inj] at lower
  simpa only [T,card_product,card_attach] using lower

private noncomputable def reflect (s : ℝ × ℂ) : ℝ × ℂ := (s.1,conj s.2)

private theorem reflect_sig (a b : ℂ) : reflect (signature (a,b))=signature (b,a) := by
  apply Prod.ext
  · change ‖a‖^2+‖b‖^2=‖b‖^2+‖a‖^2
    ring
  · change conj (b*conj a)=a*conj b
    simp [mul_comm]

theorem swap_card (A B : Finset ℂ) : (signatures B A).card=(signatures A B).card := by
  classical
  have incl (P Q : Finset ℂ) : (signatures Q P) ⊆ (signatures P Q).image reflect := by
    intro s h
    obtain ⟨⟨b,a⟩,edge,rfl⟩ := mem_image.mp h
    obtain ⟨hb,ha⟩ := mem_product.mp edge
    exact mem_image.mpr ⟨signature (a,b),mem_image_of_mem signature (mem_product.mpr ⟨ha,hb⟩),
      reflect_sig a b⟩
  exact le_antisymm ((card_le_card (incl A B)).trans card_image_le)
    ((card_le_card (incl B A)).trans card_image_le)

theorem max_occupancy (A B : Finset ℂ) (ha : ∀ a∈A,a≠0) (hb : ∀ b∈B,b≠0) :
    max (A.card*(levels B).card) (B.card*(levels A).card) ≤ (signatures A B).card*2 := by
  have reverse := sites_times_levels B A ha
  rw [swap_card A B] at reverse
  exact max_le (sites_times_levels A B hb) reverse

theorem max_occupancy_disjoint (A B : Finset ℂ) (ha : ∀ a∈A,a≠0) (hb : ∀ b∈B,b≠0)
    (apart : Disjoint (levels A) (levels B)) :
    max (A.card*(levels B).card) (B.card*(levels A).card) ≤ (signatures A B).card := by
  have reverse := sites_times_levels_disjoint B A ha apart.symm
  rw [swap_card A B] at reverse
  exact max_le (sites_times_levels_disjoint A B hb apart) reverse

end Erdos132.RadialOccupancy

#print axioms Erdos132.RadialOccupancy.sites_times_levels
#print axioms Erdos132.RadialOccupancy.sites_times_levels_disjoint
#print axioms Erdos132.RadialOccupancy.swap_card
#print axioms Erdos132.RadialOccupancy.max_occupancy
#print axioms Erdos132.RadialOccupancy.max_occupancy_disjoint
