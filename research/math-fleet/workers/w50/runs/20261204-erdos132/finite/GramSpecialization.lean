import IndependentDistanceClique
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos132.GramSpecialization

open Erdos132.IndependentDistanceClique (gram)
open Erdos132.PlanarGram (Plane sqDist)
open MvPolynomial

/-- A squared length divided by a common scale lifts to a ring element
whose second specialization is the common residue. -/
def lifts {R K : Type*} [CommRing R] [CommRing K] (realize : R →+* ℝ)
    (specialize : R →+* K) (scale : ℝ) (residue : K) (length : ℝ) : Prop :=
  ∃ u : R, length = scale * realize u ∧ specialize u = residue

private theorem map_gram {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (a b c d e g : R) : f (gram a b c d e g) = gram (f a) (f b) (f c) (f d) (f e) (f g) := by
  have two : f (2:R)=(2:K) := by
    convert map_add f (1:R) 1 using 1 <;> norm_num
  simp [gram,two]

private theorem scale_gram (s a b c d e f : ℝ) :
    gram (s*a) (s*b) (s*c) (s*d) (s*e) (s*f) = s^3*gram a b c d e f := by
  unfold gram
  ring

/-- Four planar sites cannot have all six scaled squared distances mapping
to the same residue t in a second ring when 4 t³ survives there. -/
theorem no_four {R K : Type*} [CommRing R] [CommRing K]
    (realize : R →+* ℝ) (faithful : Function.Injective realize) (specialize : R →+* K)
    (scale : ℝ) (unit : scale ≠ 0) (t : K) (survives : 4*t^3 ≠ 0)
    (a b c d : Plane)
    (ab : lifts realize specialize scale t (sqDist a b))
    (ac : lifts realize specialize scale t (sqDist a c))
    (ad : lifts realize specialize scale t (sqDist a d))
    (bc : lifts realize specialize scale t (sqDist b c))
    (bd : lifts realize specialize scale t (sqDist b d))
    (cd : lifts realize specialize scale t (sqDist c d)) : False := by
  obtain ⟨u,hu,us⟩ := ab
  obtain ⟨v,hv,vs⟩ := ac
  obtain ⟨w,hw,ws⟩ := ad
  obtain ⟨x,hx,xs⟩ := bc
  obtain ⟨y,hy,ys⟩ := bd
  obtain ⟨z,hz,zs⟩ := cd
  have phys : gram (sqDist a b) (sqDist a c) (sqDist a d)
      (sqDist b c) (sqDist b d) (sqDist c d) = 0 := PlanarGram.gram_eq_zero a b c d
  rw [hu,hv,hw,hx,hy,hz,scale_gram] at phys
  have imageZero := (mul_eq_zero.mp phys).resolve_left (pow_ne_zero _ unit)
  have inRing : gram u v w x y z = 0 := faithful (by rw [map_gram,map_zero]; exact imageZero)
  have sp := congrArg specialize inRing
  rw [map_gram,map_zero,us,vs,ws,xs,ys,zs] at sp
  apply survives
  calc
    4*t^3 = gram t t t t t t := by unfold gram; ring
    _ = 0 := sp

theorem clique_card_le_three {R K : Type*} [CommRing R] [CommRing K]
    (realize : R →+* ℝ) (faithful : Function.Injective realize) (specialize : R →+* K)
    (scale : ℝ) (unit : scale ≠ 0) (t : K) (survives : 4*t^3 ≠ 0)
    (A : Finset Plane) (covers : ∀ a∈A, ∀ b∈A, a≠b →
      lifts realize specialize scale t (sqDist a b)) : A.card ≤ 3 := by
  classical
  by_contra! many
  obtain ⟨S,sub,four⟩ := Finset.exists_subset_card_eq (show 4≤A.card by omega)
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,shape⟩ := Finset.card_eq_four.mp four
  have ha : a∈A := sub (by simp [shape])
  have hb : b∈A := sub (by simp [shape])
  have hc : c∈A := sub (by simp [shape])
  have hd : d∈A := sub (by simp [shape])
  exact no_four realize faithful specialize scale unit t survives a b c d
    (covers a ha b hb ab) (covers a ha c hc ac) (covers a ha d hd ad)
    (covers b hb c hc bc) (covers b hb d hd bd) (covers c hc d hd cd)

/-- Independent ratios together with the distinguished ratio 1 share this
specialization. Products and polynomial expressions evaluating to 1 do as well. -/
theorem normalized_clique {ι : Type*} (v : ι → ℝ) (ind : AlgebraicIndependent ℚ v)
    (scale : ℝ) (unit : scale ≠ 0) (A : Finset Plane)
    (covers : ∀ a∈A, ∀ b∈A, a≠b →
      sqDist a b = scale ∨ ∃ i, sqDist a b = scale*v i) : A.card ≤ 3 := by
  classical
  let realMap : MvPolynomial ι ℚ →+* ℝ := (MvPolynomial.aeval v).toRingHom
  let testMap : MvPolynomial ι ℚ →+* ℚ := MvPolynomial.eval (fun _ => (1 : ℚ))
  apply clique_card_le_three realMap ind testMap scale unit (1:ℚ) (by norm_num) A
  intro a ha b hb ne
  rcases covers a ha b hb ne with fixed | ⟨i,hi⟩
  · exact ⟨1,by simpa [realMap] using fixed,map_one _⟩
  · exact ⟨X i,by simpa [realMap] using hi,by simp [testMap]⟩

/-- A single nonzero residue of integer squared lengths is clique-free over
every modulus for which its regular-tetrahedron determinant survives. -/
theorem residue_clique (m : ℕ) (t : ZMod m) (survives : 4*t^3 ≠ 0)
    (scale : ℝ) (unit : scale ≠ 0) (A : Finset Plane)
    (covers : ∀ a∈A, ∀ b∈A, a≠b → ∃ z : ℤ, sqDist a b = scale*(z:ℝ) ∧
      (z : ZMod m) = t) : A.card ≤ 3 := by
  exact clique_card_le_three (Int.castRingHom ℝ) (by
    intro a b eq
    change (a:ℝ)=(b:ℝ) at eq
    exact_mod_cast eq) (Int.castRingHom (ZMod m)) scale unit t survives A covers

end Erdos132.GramSpecialization
#print axioms Erdos132.GramSpecialization.no_four
#print axioms Erdos132.GramSpecialization.clique_card_le_three
#print axioms Erdos132.GramSpecialization.normalized_clique
#print axioms Erdos132.GramSpecialization.residue_clique
import IndependentDistanceClique
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos132.GramSpecialization

open Erdos132.IndependentDistanceClique (gram)
open Erdos132.PlanarGram (Plane sqDist)
open MvPolynomial

/-- A squared length divided by a common scale lifts to a ring element
whose second specialization is the common residue. -/
def lifts {R K : Type*} [CommRing R] [CommRing K] (realize : R →+* ℝ)
    (specialize : R →+* K) (scale : ℝ) (residue : K) (length : ℝ) : Prop :=
  ∃ u : R, length = scale * realize u ∧ specialize u = residue

private theorem map_gram {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (a b c d e g : R) : f (gram a b c d e g) = gram (f a) (f b) (f c) (f d) (f e) (f g) := by
  simp [gram]

private theorem scale_gram (s a b c d e f : ℝ) :
    gram (s*a) (s*b) (s*c) (s*d) (s*e) (s*f) = s^3*gram a b c d e f := by
  unfold gram
  ring

/-- Four planar sites cannot have all six scaled squared distances mapping
to the same residue t in a second ring when 4 t³ survives there. -/
theorem no_four {R K : Type*} [CommRing R] [CommRing K]
    (realize : R →+* ℝ) (faithful : Function.Injective realize) (specialize : R →+* K)
    (scale : ℝ) (unit : scale ≠ 0) (t : K) (survives : 4*t^3 ≠ 0)
    (a b c d : Plane)
    (ab : lifts realize specialize scale t (sqDist a b))
    (ac : lifts realize specialize scale t (sqDist a c))
    (ad : lifts realize specialize scale t (sqDist a d))
    (bc : lifts realize specialize scale t (sqDist b c))
    (bd : lifts realize specialize scale t (sqDist b d))
    (cd : lifts realize specialize scale t (sqDist c d)) : False := by
  obtain ⟨u,hu,us⟩ := ab
  obtain ⟨v,hv,vs⟩ := ac
  obtain ⟨w,hw,ws⟩ := ad
  obtain ⟨x,hx,xs⟩ := bc
  obtain ⟨y,hy,ys⟩ := bd
  obtain ⟨z,hz,zs⟩ := cd
  have phys : gram (sqDist a b) (sqDist a c) (sqDist a d)
      (sqDist b c) (sqDist b d) (sqDist c d) = 0 := PlanarGram.gram_eq_zero a b c d
  rw [hu,hv,hw,hx,hy,hz,scale_gram] at phys
  have imageZero := (mul_eq_zero.mp phys).resolve_left (pow_ne_zero _ unit)
  have inRing : gram u v w x y z = 0 := faithful (by rw [map_gram,map_zero]; exact imageZero)
  have sp := congrArg specialize inRing
  rw [map_gram,map_zero,us,vs,ws,xs,ys,zs] at sp
  apply survives
  calc
    4*t^3 = gram t t t t t t := by unfold gram; ring
    _ = 0 := sp

theorem clique_card_le_three {R K : Type*} [CommRing R] [CommRing K]
    (realize : R →+* ℝ) (faithful : Function.Injective realize) (specialize : R →+* K)
    (scale : ℝ) (unit : scale ≠ 0) (t : K) (survives : 4*t^3 ≠ 0)
    (A : Finset Plane) (covers : ∀ a∈A, ∀ b∈A, a≠b →
      lifts realize specialize scale t (sqDist a b)) : A.card ≤ 3 := by
  classical
  by_contra! many
  obtain ⟨S,sub,four⟩ := Finset.exists_subset_card_eq (show 4≤A.card by omega)
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,shape⟩ := Finset.card_eq_four.mp four
  have ha : a∈A := sub (by simp [shape])
  have hb : b∈A := sub (by simp [shape])
  have hc : c∈A := sub (by simp [shape])
  have hd : d∈A := sub (by simp [shape])
  exact no_four realize faithful specialize scale unit t survives a b c d
    (covers a ha b hb ab) (covers a ha c hc ac) (covers a ha d hd ad)
    (covers b hb c hc bc) (covers b hb d hd bd) (covers c hc d hd cd)

/-- Independent ratios together with the distinguished ratio 1 share this
specialization. Products and polynomial expressions evaluating to 1 do as well. -/
theorem normalized_clique {ι : Type*} (v : ι → ℝ) (ind : AlgebraicIndependent ℚ v)
    (scale : ℝ) (unit : scale ≠ 0) (A : Finset Plane)
    (covers : ∀ a∈A, ∀ b∈A, a≠b →
      sqDist a b = scale ∨ ∃ i, sqDist a b = scale*v i) : A.card ≤ 3 := by
  classical
  let realMap : MvPolynomial ι ℚ →+* ℝ := (MvPolynomial.aeval v).toRingHom
  let testMap : MvPolynomial ι ℚ →+* ℚ := MvPolynomial.eval (fun _ => (1 : ℚ))
  apply clique_card_le_three realMap ind testMap scale unit (1:ℚ) (by norm_num) A
  intro a ha b hb ne
  rcases covers a ha b hb ne with fixed | ⟨i,hi⟩
  · exact ⟨1,by simpa [realMap] using fixed,map_one _⟩
  · exact ⟨X i,by simpa [realMap] using hi,by simp [testMap]⟩

/-- A single nonzero residue of integer squared lengths is clique-free over
every modulus for which its regular-tetrahedron determinant survives. -/
theorem residue_clique (m : ℕ) (t : ZMod m) (survives : 4*t^3 ≠ 0)
    (scale : ℝ) (unit : scale ≠ 0) (A : Finset Plane)
    (covers : ∀ a∈A, ∀ b∈A, a≠b → ∃ z : ℤ, sqDist a b = scale*(z:ℝ) ∧
      (z : ZMod m) = t) : A.card ≤ 3 := by
  exact clique_card_le_three (Int.castRingHom ℝ) (by
    intro a b eq
    exact_mod_cast eq) (Int.castRingHom (ZMod m)) scale unit t survives A covers

end Erdos132.GramSpecialization
#print axioms Erdos132.GramSpecialization.no_four
#print axioms Erdos132.GramSpecialization.clique_card_le_three
#print axioms Erdos132.GramSpecialization.normalized_clique
#print axioms Erdos132.GramSpecialization.residue_clique
