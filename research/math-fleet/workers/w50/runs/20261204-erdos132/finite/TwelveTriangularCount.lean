import TwelveTriangularEncoding
import OMAStatements.S_erdos_132

namespace Erdos132.TwelveTriangular
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (pairMultiplicity)
noncomputable section

def radius (L : ℝ) (d : ℤ) : ℝ := Real.sqrt (L*(d : ℝ)/3)

theorem distance_level {L : ℝ} (pos : 0<L) {p r : Plane} {i j : Site}
    (measured : 3*sqDist p r=L*(level i j : ℝ)) (d : ℤ) (hd : 0≤d) :
    dist p r=radius L d ↔ level i j=d := by
  have cast : (0 : ℝ)≤(d : ℝ) := by exact_mod_cast hd
  have rad : (radius L d)^2=L*(d : ℝ)/3 := Real.sq_sqrt (by positivity)
  change 3*(dist p r)^2=L*(level i j : ℝ) at measured
  constructor
  · intro h
    rw [h,rad] at measured
    have eq : L*(level i j : ℝ)=L*(d : ℝ) := by linarith
    have units := mul_left_cancel₀ pos.ne' eq
    exact_mod_cast units
  · intro h
    rw [h] at measured
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [rad]
    linarith

private theorem mapped_count {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (f : ι ↪ κ) (P : κ → κ → Prop) [DecidableRel P] :
    (((univ.map f).offDiag).filter (fun e => P e.1 e.2)).card=
      ((univ : Finset (ι × ι)).filter (fun e => e.1≠e.2 ∧ P (f e.1) (f e.2))).card := by
  classical
  let e : (ι × ι) ↪ (κ × κ) := ⟨fun x => (f x.1,f x.2),fun a b h =>
    Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩
  let I := (univ : Finset (ι × ι)).filter (fun a => a.1≠a.2 ∧ P (f a.1) (f a.2))
  have image : I.map e=((univ.map f).offDiag.filter (fun t => P t.1 t.2)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_map.mp hz
      obtain ⟨ne,edge⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,mem_map.mpr ⟨j,mem_univ _,rfl⟩,f.injective.ne ne⟩,edge⟩
    · rcases z with ⟨x,y⟩
      intro hz
      obtain ⟨old,edge⟩ := mem_filter.mp hz
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp old
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨(i,j),mem_filter.mpr
        ⟨mem_univ _,fun eq => ne (congrArg f eq),edge⟩,rfl⟩
  calc
    _ = (I.map e).card := congrArg Finset.card image.symm
    _ = I.card := Finset.card_map _

theorem original_multiplicity {A : Finset Plane} (f : ↥A ↪ Site) {L : ℝ} (pos : 0<L)
    (measured : ∀ p r : ↥A,3*sqDist p.val r.val=L*(level (f p) (f r) : ℝ))
    (d : ℤ) (hd : 0≤d) :
    pairMultiplicity A (radius L d)=multiplicity (univ.map f) d := by
  classical
  let includeSite : ↥A ↪ Plane := ⟨Subtype.val,Subtype.val_injective⟩
  have cover : univ.map includeSite=A := by
    ext z
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact i.property
    · intro h
      exact mem_map.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩
  have countA := mapped_count includeSite (fun a b => dist a b=radius L d)
  rw [cover] at countA
  have countF := mapped_count f (fun i j => level i j=d)
  have same : ((univ : Finset (↥A × ↥A)).filter
      (fun e => e.1≠e.2 ∧ dist e.1.val e.2.val=radius L d))=
      ((univ : Finset (↥A × ↥A)).filter
      (fun e => e.1≠e.2 ∧ level (f e.1) (f e.2)=d)) := by
    ext e
    simp only [mem_filter,mem_univ,true_and,distance_level pos (measured e.1 e.2) d hd]
  exact congrArg (fun k : ℕ => k/2) (countA.trans ((congrArg Finset.card same).trans countF.symm))

end
end Erdos132.TwelveTriangular
#print axioms Erdos132.TwelveTriangular.distance_level
#print axioms Erdos132.TwelveTriangular.original_multiplicity
