import LiftCenteredOriginalSpatialChart
import QuantitativePolynomialVectorPlanarChart
import Mathlib.NumberTheory.Bertrand

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher
open scoped BigOperators

def OriginalPhysicalSpatialBox.weakenDensity {p B : ℕ} [Fact p.Prime]
    {A : Set (Fin 3 → ZMod p)} {d d' : ℝ} (C : OriginalPhysicalSpatialBox p B A d) (h : d'≤d) :
    OriginalPhysicalSpatialBox p B A d' :=
  { C with mass := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans C.mass }

/-- From any positive genuine spatial box, refine two specified physical
coordinates to one vector-valued biaffine model on a positive spatial
subbox, with all three axes on the new shared stride. At fixed density
the necessary parent side is polynomial in the requested final side. -/
theorem positive_original_spatial_plane_refinement (d : ℝ) (dp : 0<d) (du : d≤1) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ ∃ C₀ E : ℕ, 0<C₀ ∧ 0<E ∧
    ∀ (I : Type) [Fintype I] (B B₀ p : ℕ) [Fact p.Prime] (A : Set (Fin 3 → ZMod p))
      (C : OriginalPhysicalSpatialBox p B₀ A d), C₀*(B+1)^E≤C.K →
    ∀ (D : Set (Fin 2 → ZMod p)) (F : (Fin 2 → ZMod p) → I → ZMod p),
      (∀ v ∈ A, (![v 0,v 1] : Fin 2 → ZMod p) ∈ D) →
      (∀ i w, IsAddFreimanHom 6 {t | Function.update w i t ∈ D} Set.univ
        (fun t => F (Function.update w i t))) →
      ∃ a b c e : I → ZMod p, Nonempty (OriginalPhysicalSpatialBox p B
        {v | v ∈ A ∧ ∀ i, F ![v 0,v 1] i=a i+v 0*b i+v 1*c i+(v 0*v 1)*e i} ε) := by
  classical
  let τ := d/4608
  have tp : 0<τ := by dsimp only [τ]; positivity
  have tu : τ≤1 := by dsimp only [τ]; linarith
  obtain ⟨η,ep,_,C₀,E,cp,ex,planar⟩ := quantitative_polynomial_vector_planar_chart τ tp tu
  let gain := ((η/48)*η^3/8192)*(d/2)
  refine ⟨min gain 1,lt_min (by dsimp only [gain]; positivity) (by norm_num),min_le_right _ _,
    C₀,E,cp,ex,?_⟩
  intro I instI B B₀ p instP A C large D F project laws
  letI : Fintype I := instI
  letI : Fact p.Prime := instP
  obtain ⟨P,pp,lo₀,hi₀⟩ := Nat.exists_prime_lt_and_le_two_mul (24*C.K) (by have := C.positive; omega)
  letI : Fact P.Prime := ⟨pp⟩
  have lo : 24*C.K≤P := lo₀.le
  have hi : P≤48*C.K := by omega
  have nz : 0<C.step.val := Nat.pos_of_ne_zero (fun e => C.nonzero (by
    rw [←ZMod.natCast_zmod_val C.step,e,Nat.cast_zero]))
  have fitPrime : P≤p := calc
    _ ≤ 48*C.K := hi
    _ ≤ 48*(C.step.val*C.K) := Nat.mul_le_mul_left 48 (by simpa only [one_mul] using Nat.mul_le_mul_right C.K nz)
    _ ≤ _ := C.drift
  obtain ⟨T,U,planeMass,fibers,actual⟩ := original_spatial_box_heavy_projection C dp
  let o : Fin 2 → ZMod p := ![C.base 0,C.base 1]
  let S := T.image (centeredOriginalPlaneIndex (P:=P) C.K)
  let ξ := fun x => F (centeredOriginalPlaneValue C.K o C.step x)
  have inside (z) (hz : z ∈ T) :
      (![o 0+z.1.val • C.step,o 1+z.2.val • C.step] : Fin 2 → ZMod p) ∈ D := by
    have side : 0<C.len 2 := C.positive.trans_le (C.shape 2).1
    have pos : 0<d/2*(C.len 2:ℝ) := by positivity
    have u : (U z).Nonempty := card_pos.mp (by exact_mod_cast pos.trans_le (fibers z hz))
    obtain ⟨k,hk⟩ := u
    exact project _ (actual z hz k hk)
  obtain ⟨card,_,rebase⟩ := centered_original_plane_rebase C.positive lo (C.shape 0).2.le
    (C.shape 1).2.le T o C.step D F inside laws
  have cap : (P:ℝ)*P≤2304*((C.len 0*C.len 1:ℕ):ℝ) := calc
    _ ≤ (48*(C.K:ℝ))*(48*(C.K:ℝ)) := by exact_mod_cast Nat.mul_le_mul hi hi
    _ = 2304*((C.K*C.K:ℕ):ℝ) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul (C.shape 0).1 (C.shape 1).1) (by norm_num)
  have dense : τ*((P:ℝ)*P)≤S.card := calc
    _ ≤ τ*(2304*((C.len 0*C.len 1:ℕ):ℝ)) := mul_le_mul_of_nonneg_left cap tp.le
    _ = (d/2)*((C.len 0*C.len 1:ℕ):ℝ) := by dsimp only [τ]; ring
    _ ≤ T.card := planeMass
    _ = S.card := by exact_mod_cast card.symm
  have px (z : ZMod P) : IsAddFreimanHom 6 {x | (![x,z] : Fin 2 → ZMod P) ∈ S}
      Set.univ (fun x => ξ ![x,z]) := by
    have update (x : ZMod P) : Function.update (![0,z] : Fin 2 → ZMod P) 0 x=![x,z] := by
      funext i; fin_cases i <;> simp
    simpa only [S,ξ,update] using rebase 0 ![0,z]
  have py (x : ZMod P) : IsAddFreimanHom 6 {z | (![x,z] : Fin 2 → ZMod P) ∈ S}
      Set.univ (fun z => ξ ![x,z]) := by
    have update (z : ZMod P) : Function.update (![x,0] : Fin 2 → ZMod P) 1 z=![x,z] := by
      funext i; fin_cases i <;> simp
    simpa only [S,ξ,update] using rebase 1 ![x,0]
  obtain ⟨Γ,size⟩ := planar I B P p fitPrime (large.trans (by omega)) S ξ dense px py
  obtain ⟨a,b,c,e,⟨out⟩⟩ := lift_centered_original_spatial_chart C lo hi ep (by positivity : 0<η/48)
    (by positivity : 0≤d/2) T U fibers actual F Γ size
  exact ⟨a,b,c,e,⟨out.weakenDensity (min_le_left _ _)⟩⟩

end E138Regularity.PhysicalProbeSampling
