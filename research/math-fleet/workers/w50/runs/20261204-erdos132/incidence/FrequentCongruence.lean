import FrequentDistanceWitness

namespace Erdos132.FrequentCongruence

open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.PopularCircumcenters (popular)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- An arbitrary assignment of q colours to the sites leaves two like-coloured
sites at a frequent distance whenever n > q(2R+1). -/
theorem same_colour {κ : Type*} [Fintype κ] (A : Finset Plane) (c : Plane → κ)
    (large : Fintype.card κ*(2*(rareDistances A).card+1)<A.card) :
    ∃ x∈A, ∃ y∈A, x≠y ∧ dist x y∈popular A ∧ c x=c y := by
  classical
  letI : Nonempty κ := ⟨c 0⟩
  obtain ⟨B,sub,size,all⟩ := FrequentDistanceWitness.frequent_clique A (Fintype.card κ)
    Fintype.card_pos large
  by_contra none
  have inj : Set.InjOn c (B : Set Plane) := by
    intro x hx y hy eq
    by_contra ne
    exact none ⟨x,sub hx,y,sub hy,ne,all x hx y hy ne,eq⟩
  have count := Finset.card_le_univ (B.image c)
  rw [card_image_of_injOn inj,size] at count
  omega

/-- The two coordinates of some frequent displacement vanish simultaneously
in any prescribed finite residue ring as soon as n > |K|²(2R+1).
The coordinate labellings may be chosen intrinsically on the finite sites. -/
theorem coordinate_residues {R K : Type*} [CommRing R] [CommRing K] [Fintype K]
    (A : Finset Plane) (X Y : Plane → R) (reduce : R →+* K)
    (large : (Fintype.card K)^2*(2*(rareDistances A).card+1)<A.card) :
    ∃ x∈A, ∃ y∈A, x≠y ∧ dist x y∈popular A ∧
      reduce (X x-X y)=0 ∧ reduce (Y x-Y y)=0 ∧
      reduce ((X x-X y)^2+(Y x-Y y)^2)=0 := by
  let colour (x : Plane) : K×K := (reduce (X x),reduce (Y x))
  have bound : Fintype.card (K×K)*(2*(rareDistances A).card+1)<A.card := by
    simpa only [Fintype.card_prod,pow_two] using large
  obtain ⟨x,hx,y,hy,ne,pop,eq⟩ := same_colour A colour bound
  have first : reduce (X x)=reduce (X y) := congrArg Prod.fst eq
  have second : reduce (Y x)=reduce (Y y) := congrArg Prod.snd eq
  refine ⟨x,hx,y,hy,ne,pop,?_,?_,?_⟩ <;> simp [first,second]

/-- In particular, if the two coordinate labels lie in the integer lattice,
some frequent pair differs by a multiple of m in both coordinates. -/
theorem integer_modulus (A : Finset Plane) (X Y : Plane → ℤ) (m : ℕ) [NeZero m]
    (large : m^2*(2*(rareDistances A).card+1)<A.card) :
    ∃ x∈A, ∃ y∈A, x≠y ∧ dist x y∈popular A ∧
      (m:ℤ) ∣ X x-X y ∧ (m:ℤ) ∣ Y x-Y y ∧
      (m:ℤ)^2 ∣ (X x-X y)^2+(Y x-Y y)^2 := by
  have bound : (Fintype.card (ZMod m))^2*(2*(rareDistances A).card+1)<A.card := by
    simpa only [ZMod.card] using large
  obtain ⟨x,hx,y,hy,ne,pop,rx,ry,_⟩ := coordinate_residues A X Y (Int.castRingHom (ZMod m)) bound
  have dx := (ZMod.intCast_zmod_eq_zero_iff_dvd (X x-X y) m).mp rx
  have dy := (ZMod.intCast_zmod_eq_zero_iff_dvd (Y x-Y y) m).mp ry
  refine ⟨x,hx,y,hy,ne,pop,dx,dy,?_⟩
  obtain ⟨u,hu⟩ := dx
  obtain ⟨v,hv⟩ := dy
  exact ⟨u^2+v^2,by rw [hu,hv]; ring⟩

end Erdos132.FrequentCongruence
#print axioms Erdos132.FrequentCongruence.same_colour
#print axioms Erdos132.FrequentCongruence.coordinate_residues
#print axioms Erdos132.FrequentCongruence.integer_modulus
