import W863Veronese
import W863SegreClosed
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The inverse image of an algebraic set under the quadratic Veronese map
is defined by homogeneous substitution. An upstairs linear detector becomes
an actual homogeneous quadratic detector on the original coordinates. -/
namespace W863Veronese

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863FlagGeometry W863SegreCalculus
open scoped BigOperators

variable {n k : ℕ}

def preimage (Y : Set (HSpace (dim n n))) : Set (HSpace n) :=
  Full n ∩ (fun x : HSpace n => matrixTensor x x) ⁻¹' Y

theorem mem_preimage_projPt (Y : Set (HSpace (dim n n))) {z : Coordinates n} (hz : z ≠ 0) :
    projPt z ∈ preimage Y ↔ projPt (tensor z z) ∈ Y := by
  constructor
  · intro h
    rw [projPt_tensor]
    exact h.2
  · intro h
    refine ⟨⟨z,by trivial,hz,rfl⟩, ?_⟩
    change matrixTensor (projPt z) (projPt z) ∈ Y
    rwa [← projPt_tensor]

noncomputable def quadraticCoordinate (n : ℕ) (t : Fin (dim n n + 1)) :
    MvPolynomial (Fin (n+1)) ℂ :=
  MvPolynomial.X ((index n n).symm t).1 * MvPolynomial.X ((index n n).symm t).2

theorem quadraticCoordinate_homogeneous (n : ℕ) (t : Fin (dim n n + 1)) :
    (quadraticCoordinate n t).IsHomogeneous 2 :=
  (MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)

theorem eval_quadraticCoordinate (z : Coordinates n) (t : Fin (dim n n + 1)) :
    MvPolynomial.eval z (quadraticCoordinate n t) = tensor z z t := by
  simp only [quadraticCoordinate, map_mul, MvPolynomial.eval_X, tensor]

noncomputable def quadraticSubstitute (n : ℕ) (p : MvPolynomial (Fin (dim n n + 1)) ℂ) :
    MvPolynomial (Fin (n+1)) ℂ := MvPolynomial.aeval (quadraticCoordinate n) p

theorem quadraticSubstitute_homogeneous {d : ℕ} {p : MvPolynomial (Fin (dim n n + 1)) ℂ}
    (hp : p.IsHomogeneous d) : (quadraticSubstitute n p).IsHomogeneous (2*d) :=
  hp.aeval (quadraticCoordinate n) (quadraticCoordinate_homogeneous n)

theorem eval_quadraticSubstitute (p : MvPolynomial (Fin (dim n n + 1)) ℂ) (z : Coordinates n) :
    MvPolynomial.eval z (quadraticSubstitute n p) = MvPolynomial.eval (tensor z z) p := by
  change MvPolynomial.aeval z (MvPolynomial.aeval (quadraticCoordinate n) p) =
    MvPolynomial.aeval (tensor z z) p
  rw [MvPolynomial.comp_aeval_apply]
  have coords : (fun i => MvPolynomial.aeval z (quadraticCoordinate n i)) = tensor z z :=
    funext (eval_quadraticCoordinate z)
  rw [coords]

theorem projAlg_preimage {Y : Set (HSpace (dim n n))} (hY : ProjAlg (dim n n) Y) :
    ProjAlg n (preimage Y) := by
  obtain ⟨P,homogeneous,locus⟩ := hY
  refine ⟨quadraticSubstitute n '' P, ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨d,hd⟩ := homogeneous p hp
    exact ⟨2*d,quadraticSubstitute_homogeneous hd⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨z,_,hz,hzx⟩ := hx.1
      subst x
      have big := (mem_preimage_projPt Y hz).mp hx
      obtain ⟨w,hw,point,vanishes⟩ := (locus _).mp big
      obtain ⟨a,_,scaled⟩ := (projPt_eq_iff (tensor_ne_zero hz hz) hw).mp point.symm
      have coordinates : tensor z z = a • w := funext scaled
      refine ⟨z,hz,rfl,?_⟩
      rintro _ ⟨p,hp,rfl⟩
      obtain ⟨d,hd⟩ := homogeneous p hp
      rw [eval_quadraticSubstitute, coordinates, W863SegreClosed.eval_smul hd, vanishes p hp, mul_zero]
    · rintro ⟨z,hz,rfl,vanishes⟩
      apply (mem_preimage_projPt Y hz).mpr
      apply (locus _).mpr
      refine ⟨tensor z z,tensor_ne_zero hz hz,rfl,?_⟩
      intro p hp
      exact (eval_quadraticSubstitute p z).symm.trans (vanishes _ ⟨p,hp,rfl⟩)

noncomputable def quadraticDetector (row : Coordinates (dim n n)) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ i, MvPolynomial.C (row i) * quadraticCoordinate n i

theorem quadraticDetector_homogeneous (row : Coordinates (dim n n)) :
    (quadraticDetector row).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (quadraticCoordinate_homogeneous n i).C_mul _

theorem eval_quadraticDetector (row : Coordinates (dim n n)) (z : Coordinates n) :
    MvPolynomial.eval z (quadraticDetector row) = ∑ i, row i * tensor z z i := by
  simp only [quadraticDetector, map_sum, map_mul, MvPolynomial.eval_C, eval_quadraticCoordinate]

theorem quadratic_detectors {Y : Set (HSpace (dim n n))} (hY : SmallSupport (dim n n) k Y) :
    ∃ P : Fin (k+1) → MvPolynomial (Fin (n+1)) ℂ, (∀ i, (P i).IsHomogeneous 2) ∧
      ∀ z : Coordinates n, z ≠ 0 → projPt z ∈ preimage Y →
        ∃ i, MvPolynomial.eval z (P i) ≠ 0 := by
  obtain ⟨L,detects⟩ := hY.2
  refine ⟨fun i => quadraticDetector (L i), fun i => quadraticDetector_homogeneous (L i), ?_⟩
  intro z hz member
  obtain ⟨i,hi⟩ := detects (tensor z z) (tensor_ne_zero hz hz) ((mem_preimage_projPt Y hz).mp member)
  exact ⟨i, fun zero => hi ((eval_quadraticDetector (L i) z).symm.trans zero)⟩

end W863Veronese
