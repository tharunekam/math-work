import PrimePowerHeight
import CongruenceDiameter
import EisensteinTernary
import EisensteinInert
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Erdos132.EisensteinPolynomialHeight

open Finset
open Erdos132.DiameterArc (Plane)
open Erdos132.EisensteinTernary (Site normSq)
open Erdos132.PrimePowerHeight (exponent weight)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical BigOperators

/-- A collision modulo p^e yields a *globally* rare distance with squared
integer norm divisible by p^(2e). The distance cannot be produced by pairs
in different residue fibres since the Eisenstein form is inert at p. -/
theorem witness (A : Finset Plane) (site : Plane → Site) (label : ℝ → ℤ)
    (model : ∀ x∈A, ∀ y∈A, label (dist x y)=normSq (site x) (site y))
    {p : ℕ} (hp : p.Prime) (inert : p%3=2) (e : ℕ) (size : (p^e)^2<A.card) :
    ∃ d∈rareDistances A, (p:ℤ)^(2*e) ∣ label d := by
  classical
  let m := p^e
  let _ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let tag (x : Plane) : ZMod m × ZMod m := ((site x).1,(site x).2)
  have fewer : (univ : Finset (ZMod m × ZMod m)).card < A.card := by
    simpa only [card_univ,Fintype.card_prod,ZMod.card,pow_two,m] using size
  obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to fewer
    (fun x (_ : x∈A) => Finset.mem_univ (tag x))
  apply CongruenceDiameter.exists_rare_of_collision A tag (fun d => (p:ℤ)^(2*e) ∣ label d) _
    ⟨a,ha,b,hb,ne,eq⟩
  intro x hx y hy _
  rw [model x hx y hy]
  change ((p:ℤ)^(2*e) ∣ ((site x).1-(site y).1)^2-((site x).1-(site y).1)*
    ((site x).2-(site y).2)+((site x).2-(site y).2)^2) ↔ tag x=tag y
  rw [EisensteinInert.prime_power_iff hp inert]
  have cast_m : (m:ℤ)=(p:ℤ)^e := by simp [m]
  rw [←cast_m,←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub,sub_eq_zero]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem height_count (A : Finset Plane) (site : Plane → Site) (label : ℝ → ℤ)
    (model : ∀ x∈A, ∀ y∈A, label (dist x y)=normSq (site x) (site y))
    (D : ℕ) (height : ∀ d∈rareDistances A,0<label d ∧ label d≤(A.card^D:ℕ))
    (P : Finset ℕ) (eligible : ∀ p∈P,p.Prime ∧ p%3=2)
    (two : 2≤A.card) (large : (∏ p∈P,p^2)<A.card) :
    P.card≤D*(rareDistances A).card := by
  have budget := PrimePowerHeight.witness_product (rareDistances A) label
    (fun d hd => (height d hd).1) P A.card (A.card^D) (fun p hp => (eligible p hp).1)
    (fun d hd => (height d hd).2) (by
      intro p hp
      obtain ⟨prime,inert⟩ := eligible p hp
      let e := exponent p A.card
      have small : (p^e)^2<A.card := by
        rw [show (p^e)^2=weight p A.card from PrimePowerHeight.weight_as_square _ _]
        exact (PrimePowerHeight.bounds two prime).1
      obtain ⟨d,hd,h⟩ := witness A site label model prime inert e small
      refine ⟨d,hd,?_⟩
      simpa only [weight,Nat.cast_pow,pow_mul,e] using h)
  exact PrimePowerHeight.count P A.card D _ two (fun p hp => (eligible p hp).1) budget large

/-- For every fixed polynomial height exponent, the number of rare lengths
diverges uniformly on all normalized triangular-lattice configurations.
The height bound only concerns the rare squared norm values. -/
theorem eventually_many (D m : ℕ) : ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card →
    ∀ (site : Plane → Site) (label : ℝ → ℤ),
    (∀ x∈A, ∀ y∈A, label (dist x y)=normSq (site x) (site y)) →
    (∀ d∈rareDistances A,0<label d ∧ label d≤(A.card^D:ℕ)) →
    m≤(rareDistances A).card := by
  obtain ⟨P,size,eligible⟩ := PrimePowerHeight.inert_list (D*(m-1)+1)
  refine ⟨(∏ p∈P,p^2)+2,?_⟩
  intro A large site label model height
  have bound := height_count A site label model D height P eligible (by omega) (by omega)
  rw [size] at bound
  by_contra! few
  have scaled := Nat.mul_le_mul_left D (show (rareDistances A).card≤ m-1 by omega)
  omega

/-- A real similarity factor supplies the integer norm model by taking a
floor after scaling; this formulation covers translations and rotations. -/
theorem of_similarity (D m : ℕ) : ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card →
    ∀ (site : Plane → Site) (s : ℝ), 0<s →
    (∀ x∈A, ∀ y∈A, ((normSq (site x) (site y):ℤ):ℝ)=s*(dist x y)^2) →
    (∀ d∈rareDistances A,s*d^2≤(A.card^D:ℕ)) → m≤(rareDistances A).card := by
  obtain ⟨N,applyN⟩ := eventually_many D m
  refine ⟨N,?_⟩
  intro A large site s pos coordinates height
  apply applyN A large site (fun d => ⌊s*d^2⌋)
  · intro x hx y hy
    rw [←coordinates x hx y hy,Int.floor_intCast]
  · intro d hd
    obtain ⟨⟨x,y⟩,hm,heq⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hm
    have val := coordinates x hx y hy
    change dist x y=d at heq
    rw [heq] at val
    have positive : 0<s*d^2 := mul_pos pos (pow_pos (heq ▸ dist_pos.mpr ne) _)
    have lo : (0:ℝ)<(normSq (site x) (site y):ℝ) := by rw [val]; exact positive
    have up : (normSq (site x) (site y):ℝ)≤(A.card^D:ℕ) := val.le.trans (height d hd)
    rw [←val,Int.floor_intCast]
    exact ⟨by exact_mod_cast lo,by exact_mod_cast up⟩

end Erdos132.EisensteinPolynomialHeight
#print axioms Erdos132.EisensteinPolynomialHeight.witness
#print axioms Erdos132.EisensteinPolynomialHeight.height_count
#print axioms Erdos132.EisensteinPolynomialHeight.eventually_many
#print axioms Erdos132.EisensteinPolynomialHeight.of_similarity
