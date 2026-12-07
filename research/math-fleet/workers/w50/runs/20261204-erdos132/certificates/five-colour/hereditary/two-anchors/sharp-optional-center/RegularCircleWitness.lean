import CircleSharpDefect
import OldSpokeCosines

namespace Erdos132.RegularCircleWitness
open Finset OldSpokeCosines IndexedCircleSpokes CircleRootEnclosure
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

noncomputable def model (n : ℕ) (hn : 0<n) (o : Plane) : Finset Plane :=
  polygonOf n hn (chart.symm o) 1 one_ne_zero

theorem model_card (n : ℕ) (hn : 0<n) (o : Plane) : (model n hn o).card=n :=
  polygonOf_card n hn _ 1 one_ne_zero

theorem model_radius {n : ℕ} (hn : 0<n) (o : Plane) {y : Plane} (hy : y∈model n hn o) :
    dist o y=1 := by
  letI : NeZero n := ⟨hn.ne'⟩
  have h := RegularRingCoordinates.polygon_circle n (chart.symm o) 1 one_ne_zero y hy
  rw [chart.apply_symm_apply,norm_one] at h
  exact (dist_comm o y).trans h

/-- There are at most floor(n/2) different positive chords in the full
regular polygon, with the actual Euclidean distance assigned to each angle. -/
theorem spectrum_upper {n : ℕ} (hn : 0<n) (o : Plane) :
    (spectrum (model n hn o)).card≤n/2 := by
  classical
  let P := model n hn o
  let chord (i : Fin (n/2)) := Real.sqrt (2-2*Real.cos (theta n (i.val+1)))
  have sub : spectrum P ⊆ (univ : Finset (Fin (n/2))).image chord := by
    intro d hd
    obtain ⟨⟨x,y⟩,off,dxy⟩ := mem_image.mp hd
    change dist x y=d at dxy
    obtain ⟨_,hy,_⟩ := mem_offDiag.mp off
    change y∈polygonOf n hn (chart.symm o) 1 one_ne_zero at hy
    rw [←image_vertices hn o one_ne_zero (generator hn)] at hy
    obtain ⟨j,_,code⟩ := mem_image.mp hy
    have distD : dist x (vertex o 1 (zeta n) j)=d := (congrArg (dist x) code).trans dxy
    have hit : dist x (vertex o 1 (zeta n) j)∈spectrum P := distD.symm ▸ hd
    obtain ⟨e,positive,half,cosine⟩ := old_angle hn one_ne_zero (subset_refl P) j hit
    let w := RegularCoreRecognition.relative o x/(1:ℂ)
    have normalize := observer_distance o x (a:=1) one_ne_zero (zeta n) j
    rw [distD,norm_one,one_mul] at normalize
    change d=dist w ((zeta n)^j.val) at normalize
    have square : d^2=2-2*Real.cos (theta n e) := by
      rw [normalize,spoke_square]
      change Real.cos (theta n e)=(1-‖w‖^2)/2+‖w‖*Real.cos (theta n j.val-Complex.arg w) at cosine
      linarith only [cosine]
    let i : Fin (n/2) := ⟨e-1,by omega⟩
    have idx : i.val+1=e := by dsimp [i];omega
    have nd : 0≤d := dxy ▸ dist_nonneg
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    change Real.sqrt (2-2*Real.cos (theta n (i.val+1)))=d
    rw [idx,←square,Real.sqrt_sq nd]
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (by simp)))

theorem regular_attains_half {n : ℕ} (hn : 0<n) (o : Plane) :
    (rareDistances (model n hn o)).card=n/2 := by
  let P := model n hn o
  have card : P.card=n := model_card n hn o
  have lower := CircleSharpDefect.circle_half (show (0:ℝ)<1 by norm_num) (fun y hy => model_radius hn o hy)
    (card_pos.mp (by rw [card];exact hn))
  change P.card/2≤(rareDistances P).card at lower
  rw [card] at lower
  have bounded : (rareDistances P).card≤(spectrum P).card := card_le_card (filter_subset _ _)
  exact le_antisymm (bounded.trans (spectrum_upper hn o)) lower

private theorem side_of_hexagon : ‖(zeta 6)-1‖=1 := by
  have h := spoke_square 6 1 (1:ℂ)
  have angle : theta 6 1=Real.pi/3 := by norm_num [theta] <;> ring
  rw [pow_one,norm_one,Complex.arg_one,sub_zero,angle,Real.cos_pi_div_three] at h
  rw [dist_eq_norm,norm_sub_rev (1:ℂ) (zeta 6)] at h
  nlinarith only [h,norm_nonneg (zeta 6-1)]

noncomputable def hex (o : Plane) (i : Fin 6) : Plane := vertex o 1 (zeta 6) i

theorem hex_injective (o : Plane) : Function.Injective (hex o) :=
  vertex_injective o one_ne_zero (generator (by decide : 0<6))

theorem hex_in_model {n : ℕ} (hn : 0<n) (six : 6∣n) (o : Plane) (i : Fin 6) :
    hex o i∈model n hn o := by
  letI : NeZero n := ⟨hn.ne'⟩
  let z := zeta 6
  have isSix := generator (by decide : 0<6)
  have nonzero : z≠0 := by
    intro bad
    have p : z^6=1 := isSix.pow_eq_one
    rw [bad] at p
    norm_num at p
  let u : ℂˣ := Units.mk0 (z^i.val) (pow_ne_zero _ nonzero)
  have unitRoot : u∈rootsOfUnity n ℂ := by
    apply (mem_rootsOfUnity' n u).mpr
    change (z^i.val)^n=1
    obtain ⟨k,eq⟩ := six
    calc
      _ = (z^n)^i.val := by simp only [←pow_mul];rw [Nat.mul_comm]
      _ = ((z^6)^k)^i.val := by rw [eq,pow_mul]
      _ = 1 := by rw [isSix.pow_eq_one,one_pow,one_pow]
  let t : rootsOfUnity n ℂ := ⟨u,unitRoot⟩
  exact mem_map.mpr ⟨t,mem_univ _,rfl⟩

theorem sides {i j : Fin 6} (step : j.val=i.val+1) (o : Plane) :
    dist (hex o i) (hex o j)=1 := by
  have unit : ‖zeta 6‖=1 := Complex.norm_eq_one_of_pow_eq_one
    (generator (by decide : 0<6)).pow_eq_one (by decide)
  change dist (vertex o 1 (zeta 6) i) (vertex o 1 (zeta 6) j)=1
  rw [two_vertex_dist,norm_one,one_mul,dist_eq_norm,step,pow_succ]
  have factor : (zeta 6)^i.val-(zeta 6)^i.val*zeta 6=(zeta 6)^i.val*(1-zeta 6) := by ring
  rw [factor,norm_mul,norm_pow,unit,one_pow,one_mul,norm_sub_rev,side_of_hexagon]

end Erdos132.RegularCircleWitness
#print axioms Erdos132.RegularCircleWitness.spectrum_upper
#print axioms Erdos132.RegularCircleWitness.regular_attains_half
#print axioms Erdos132.RegularCircleWitness.hex_in_model
#print axioms Erdos132.RegularCircleWitness.sides
