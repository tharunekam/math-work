import LorentzRarity
import AffineGramTransfer

namespace Erdos132.UnsplitLatticeRarity
open Finset
open Erdos132.CollinearRare (Plane)
open Erdos132.GaussianDyadic (Site)
open Erdos132.AffineGramTransfer
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

def Full (A : Finset Plane) : Prop :=
  rareDistances A=A.offDiag.image (fun p => dist p.1 p.2) ∧ A.card-1≤(rareDistances A).card

/-- Equal actual radii have equal squared differences in one injective real
coordinate, so every site has at most one neighbor of that radius to its right. -/
theorem one_coordinate {A : Finset Plane} (f : Plane → ℝ)
    (inj : Set.InjOn f (A:Set Plane))
    (same : ∀ o ∈ A, ∀ x ∈ A, ∀ y ∈ A, dist o x=dist o y →
      (f x-f o)^2=(f y-f o)^2) : Full A := by
  let M : LorentzRarity.Model A := {
    left := f
    right := f
    positive := by
      intro x hx y hy ne
      have different : f y-f x≠0 := sub_ne_zero.mpr (fun eq => ne (inj hx hy eq.symm))
      simpa only [LorentzOrder.value,pow_two] using sq_pos_of_ne_zero different
    equal := by
      intro o ho x hx y hy eq
      simpa only [LorentzOrder.value,pow_two] using same o ho x hx y hy eq
  }
  exact ⟨M.all_rare,M.pred_card_le_rare⟩

private noncomputable def proj (z : Site) : ℝ := (z.1:ℝ)+Real.sqrt 2*z.2

private theorem proj_inj : Function.Injective proj := by
  intro x y eq
  obtain ⟨a,b⟩ := IrrationalAspect.integer_coefficients irrational_sqrt_two eq
  exact Prod.ext a b

private theorem proj_sum (x y : Site) : proj (sum x y)=proj x+proj y := by
  simp only [proj,sum,Int.cast_add]
  ring

private theorem proj_diff (x y : Site) : proj (diff x y)=proj x-proj y := by
  simp only [proj,diff,Int.cast_sub]
  ring

/-- Without a nonzero pair of orthogonal integer vectors, no distance can
be frequent, irrespective of heights or the two site-coordinate ranges. -/
theorem no_orthogonal_pair (A : Finset Plane) (site : Plane → Site)
    (a b c scale : ℝ) (positive : 0<scale)
    (metric : ∀ x ∈ A, ∀ y ∈ A, scale*(dist x y)^2=quad a b c (diff (site x) (site y)))
    (unsplit : ∀ u v : Site, twiceInner a b c u v=0 → u=(0,0) ∨ v=(0,0)) : Full A := by
  have inj : Set.InjOn site (A:Set Plane) := by
    intro x hx y hy eq
    have length := metric x hx y hy
    rw [eq] at length
    have zero : quad a b c (diff (site y) (site y))=0 := by simp [diff,quad]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (length.trans zero)).resolve_left positive.ne'))
  apply one_coordinate (fun x => proj (site x)) (fun _ hx _ hy h => inj hx hy (proj_inj h))
  intro o ho x hx y hy eq
  let p := diff (site x) (site o)
  let q := diff (site y) (site o)
  have normEq : quad a b c p=quad a b c q :=
    (metric x hx o ho).symm.trans ((congrArg (fun z:ℝ => scale*z^2)
      (by simpa only [dist_comm x o,dist_comm y o] using eq)).trans (metric y hy o ho))
  have ort : twiceInner a b c (sum p q) (diff p q)=0 := by
    rw [polarize,normEq,sub_self,mul_zero]
  have val : proj (0,0)=0 := by simp [proj]
  have h : (proj p)^2=(proj q)^2 := by
    rcases unsplit _ _ ort with add | sub
    · have z := (proj_sum p q).symm.trans ((congrArg proj add).trans val)
      have opposite : proj p= -proj q := by linarith only [z]
      rw [opposite]
      ring
    · have z := (proj_diff p q).symm.trans ((congrArg proj sub).trans val)
      rw [sub_eq_zero.mp z]
  simpa only [p,q,proj_diff] using h

/-- A rectangular configuration of irrational squared aspect and an injective
horizontal coordinate also has the full n−1 bound; its vertical version follows
by the same statement for the second square. -/
theorem rectangular_projection (A : Finset Plane) (site : Plane → Site)
    (scale r : ℝ) (irr : Irrational r)
    (metric : ∀ x ∈ A, ∀ y ∈ A, scale*(dist x y)^2=IrrationalAspect.form r (site x) (site y))
    (projection : Set.InjOn (fun x => (site x).1) (A:Set Plane) ∨
      Set.InjOn (fun x => (site x).2) (A:Set Plane)) : Full A := by
  have squares (o : Plane) (ho : o∈A) (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
      (eq : dist o x=dist o y) :=
    IrrationalAspect.recover_squares irr (site x) (site o) (site y) (site o)
      ((metric x hx o ho).symm.trans ((congrArg (fun z:ℝ => scale*z^2)
        (by simpa only [dist_comm x o,dist_comm y o] using eq)).trans (metric y hy o ho)))
  rcases projection with first | second
  · apply one_coordinate (fun x => ((site x).1:ℝ))
      (fun _ hx _ hy eq => first hx hy (by exact_mod_cast eq))
    intro o ho x hx y hy eq
    have same := (squares o ho x hx y hy eq).1
    unfold IrrationalAspect.firstSquare at same
    exact_mod_cast same
  · apply one_coordinate (fun x => ((site x).2:ℝ))
      (fun _ hx _ hy eq => second hx hy (by exact_mod_cast eq))
    intro o ho x hx y hy eq
    have same := (squares o ho x hx y hy eq).2
    unfold IrrationalAspect.secondSquare at same
    exact_mod_cast same

end Erdos132.UnsplitLatticeRarity

#print axioms Erdos132.UnsplitLatticeRarity.one_coordinate
#print axioms Erdos132.UnsplitLatticeRarity.no_orthogonal_pair
#print axioms Erdos132.UnsplitLatticeRarity.rectangular_projection
