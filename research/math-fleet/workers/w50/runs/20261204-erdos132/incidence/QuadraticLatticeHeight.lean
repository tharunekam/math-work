import PrimePowerHeight
import CongruenceDiameter
import ImaginaryQuadraticInert
import ImaginaryQuadraticPowers
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Erdos132.QuadraticLatticeHeight

open Finset
open Erdos132.DiameterArc (Plane)
abbrev Site := ℤ × ℤ

def normSq (c : ℕ) (x y : Site) : ℤ :=
  (x.1-y.1)^2+(c:ℤ)*(x.2-y.2)^2
open Erdos132.PrimePowerHeight (exponent weight)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical BigOperators

/-- A collision modulo p^e yields a *globally* rare distance with squared
integer norm divisible by p^(2e). The distance cannot be produced by pairs
in different residue fibres by anisotropy of the quadratic form modulo p. -/
theorem witness (c : ℕ) (A : Finset Plane) (site : Plane → Site) (label : ℝ → ℤ)
    (model : ∀ x∈A, ∀ y∈A, label (dist x y)=normSq c (site x) (site y))
    {p : ℕ} (hp : p.Prime) (h4 : p%4=3) {r : ℤ} (hr : (p:ℤ) ∣ r^2-(c:ℤ)) (unit : ¬(p:ℤ) ∣ r)
    (e : ℕ) (size : (p^e)^2<A.card) :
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
  change ((p:ℤ)^(2*e) ∣ ((site x).1-(site y).1)^2+
    (c:ℤ)*((site x).2-(site y).2)^2) ↔ tag x=tag y
  rw [ImaginaryQuadraticPowers.prime_power_iff hp h4 hr unit]
  have cast_m : (m:ℤ)=(p:ℤ)^e := by simp [m]
  rw [←cast_m,←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub,sub_eq_zero]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem height_count (c : ℕ) (A : Finset Plane) (site : Plane → Site) (label : ℝ → ℤ)
    (model : ∀ x∈A, ∀ y∈A, label (dist x y)=normSq c (site x) (site y))
    (D : ℕ) (height : ∀ d∈rareDistances A,0<label d ∧ label d≤(A.card^D:ℕ))
    (P : Finset ℕ) (eligible : ∀ p∈P,p.Prime ∧ p%4=3 ∧ ∃ r : ℤ,
      (p:ℤ) ∣ r^2-(c:ℤ) ∧ ¬(p:ℤ) ∣ r)
    (two : 2≤A.card) (large : (∏ p∈P,p^2)<A.card) :
    P.card≤D*(rareDistances A).card := by
  have budget := PrimePowerHeight.witness_product (rareDistances A) label
    (fun d hd => (height d hd).1) P A.card (A.card^D) (fun p hp => (eligible p hp).1)
    (fun d hd => (height d hd).2) (by
      intro p hp
      obtain ⟨prime,h4,r,hr,unit⟩ := eligible p hp
      let e := exponent p A.card
      have small : (p^e)^2<A.card := by
        rw [show (p^e)^2=weight p A.card from PrimePowerHeight.weight_as_square _ _]
        exact (PrimePowerHeight.bounds two prime).1
      obtain ⟨d,hd,h⟩ := witness c A site label model prime h4 hr unit e small
      refine ⟨d,hd,?_⟩
      simpa only [weight,Nat.cast_pow,pow_mul,e] using h)
  exact PrimePowerHeight.count P A.card D _ two (fun p hp => (eligible p hp).1) budget large

/-- For every fixed polynomial height exponent, the number of rare lengths
diverges uniformly on integral models for this fixed quadratic norm.
The height bound only concerns the rare squared norm values. -/
theorem eventually_many (c : ℕ) (hc : 0<c) (D m : ℕ) : ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card →
    ∀ (site : Plane → Site) (label : ℝ → ℤ),
    (∀ x∈A, ∀ y∈A, label (dist x y)=normSq c (site x) (site y)) →
    (∀ d∈rareDistances A,0<label d ∧ label d≤(A.card^D:ℕ)) →
    m≤(rareDistances A).card := by
  obtain ⟨P,size,eligible⟩ := ImaginaryQuadraticInert.inert_list c (D*(m-1)+1) hc
  refine ⟨(∏ p∈P,p^2)+2,?_⟩
  intro A large site label model height
  have bound := height_count c A site label model D height P eligible (by omega) (by omega)
  rw [size] at bound
  by_contra! few
  have scaled := Nat.mul_le_mul_left D (show (rareDistances A).card≤ m-1 by omega)
  omega

/-- A real similarity factor supplies the integer norm model by taking a
floor after scaling; this formulation covers translations and rotations. -/
theorem of_similarity (c : ℕ) (hc : 0<c) (D m : ℕ) : ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card →
    ∀ (site : Plane → Site) (s : ℝ), 0<s →
    (∀ x∈A, ∀ y∈A, ((normSq c (site x) (site y):ℤ):ℝ)=s*(dist x y)^2) →
    (∀ d∈rareDistances A,s*d^2≤(A.card^D:ℕ)) → m≤(rareDistances A).card := by
  obtain ⟨N,applyN⟩ := eventually_many c hc D m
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
    have lo : (0:ℝ)<(normSq c (site x) (site y):ℝ) := by rw [val]; exact positive
    have up : (normSq c (site x) (site y):ℝ)≤(A.card^D:ℕ) := val.le.trans (height d hd)
    rw [←val,Int.floor_intCast]
    exact ⟨by exact_mod_cast lo,by exact_mod_cast up⟩

/-- Every integral positive-definite binary quadratic form admits the same
uniform conclusion. A common similarity factor absorbs a fixed denominator
in a rational Gram matrix. Only rare squared lengths require a height bound. -/
theorem of_binary_form (a b c : ℤ) (ha : 0<a) (hdisc : 0<4*a*c-b^2) (D m : ℕ) :
    ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card → ∀ (X Y : Plane → ℤ) (s : ℝ), 0<s →
    (∀ x∈A, ∀ y∈A, ((a*(X x-X y)^2+b*(X x-X y)*(Y x-Y y)+c*(Y x-Y y)^2:ℤ):ℝ)
      = s*(dist x y)^2) →
    (∀ d∈rareDistances A,s*d^2≤(A.card^D:ℕ)) → m≤(rareDistances A).card := by
  let q := (4*a*c-b^2).toNat
  have hq : (q:ℤ)=4*a*c-b^2 := Int.toNat_of_nonneg hdisc.le
  have qp : 0<q := by exact_mod_cast (show (0:ℤ)<q by rw [hq]; exact hdisc)
  obtain ⟨N,applyN⟩ := of_similarity q qp (D+1) m
  refine ⟨max N (4*a).toNat,?_⟩
  intro A large X Y s hs coords height
  let site (x : Plane) : Site := (2*a*X x+b*Y x,Y x)
  have factor_int : 4*a≤(A.card:ℤ) := by
    have bound := (le_max_right N (4*a).toNat).trans large
    have cast : (((4*a).toNat:ℕ):ℤ)=4*a := Int.toNat_of_nonneg (by positivity)
    exact cast ▸ (show (((4*a).toNat:ℕ):ℤ)≤(A.card:ℤ) by exact_mod_cast bound)
  have factor : (4*(a:ℝ))≤(A.card:ℝ) := by exact_mod_cast factor_int
  apply applyN A ((le_max_left _ _).trans large) site ((4*(a:ℝ))*s) (by positivity)
  · intro x hx y hy
    have identity : normSq q (site x) (site y)=
        (4*a)*(a*(X x-X y)^2+b*(X x-X y)*(Y x-Y y)+c*(Y x-Y y)^2) := by
      change ((2*a*X x+b*Y x)-(2*a*X y+b*Y y))^2+(q:ℤ)*(Y x-Y y)^2=_
      rw [hq]
      ring
    rw [identity,Int.cast_mul,coords x hx y hy]
    push_cast
    ring
  · intro d hd
    calc
      _ = (s*d^2)*(4*(a:ℝ)) := by ring
      _ ≤ (A.card^D:ℕ)*(A.card:ℝ) := mul_le_mul (height d hd) factor (by positivity) (by positivity)
      _ = _ := by push_cast; ring

end Erdos132.QuadraticLatticeHeight
#print axioms Erdos132.QuadraticLatticeHeight.witness
#print axioms Erdos132.QuadraticLatticeHeight.height_count
#print axioms Erdos132.QuadraticLatticeHeight.eventually_many
#print axioms Erdos132.QuadraticLatticeHeight.of_similarity
#print axioms Erdos132.QuadraticLatticeHeight.of_binary_form
