import ThreeResidueFactorization
import ThreeDistanceValuation

open Polynomial

namespace BealCM

private theorem map_linear_root_product {O k : Type*} [CommRing O] [CommRing k]
    (red : O →+* k) (S : Multiset O) :
    ((S.map (fun a => X-C a)).prod).map red = ((S.map red).map (fun a => X-C a)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih]

/-- If the actual six integral branch points have been chosen in a splitting
ring, reducing their full multiset gives two triples. The hypothesis is the
factorization of the integral sextic itself, before reduction. -/
theorem three_three_integral_root_reductions {O k : Type*} [CommRing O] [Field k] [CharP k 3]
    (red : O →+* k) (S : Multiset O) (x y : O) (w : k)
    (hw : w^2+w=1) (hx : (red x)^2=1)
    (hS : (S.map (fun a => X-C a)).prod = freyAtThree (C x) (C y) X) :
    S.map red = 3 • ({red x*w} : Multiset k) + 3 • ({-red x*(1+w)} : Multiset k) := by
  have hf : ((S.map red).map (fun a => X-C a)).prod =
      freyAtThree (C (red x)) (C (red y)) X := by
    rw [← map_linear_root_product red S,hS]
    simp [freyAtThree]
  calc
    S.map red = (((S.map red).map (fun a => X-C a)).prod).roots :=
      (Polynomial.roots_multiset_prod_X_sub_C _).symm
    _ = _ := by rw [hf]; exact frey_three_residue_roots _ _ _ hx hw

theorem three_three_integral_root_counts {O k : Type*} [CommRing O] [Field k] [CharP k 3]
    [DecidableEq k] (red : O →+* k) (S : Multiset O) (x y : O) (w : k)
    (hw : w^2+w=1) (hx : (red x)^2=1)
    (hS : (S.map (fun a => X-C a)).prod = freyAtThree (C x) (C y) X) :
    (S.map red).count (red x*w)=3 ∧ (S.map red).count (-red x*(1+w))=3 := by
  have hn := (frey_three_centres_frobenius (red x) w hx hw).1
  rw [three_three_integral_root_reductions red S x y w hw hx hS]
  simp [hn,hn.symm]

/-- In the valuation ring, equal reductions are precisely the root pairs of
depth one half, and different reductions give unit differences. This connects
the cluster counts above to the full normalized root-distance calculation. -/
theorem three_distance_iff_same_residue {K O k : Type*} [Field K] [CommRing O] [Field k]
    (v : AddValuation K (WithTop ℚ)) (h₃ : v (3:K)=1)
    (incl : O →+* K) (red : O →+* k) (hred : ∀ a, red a=0 ↔ 0<v (incl a))
    (x y : ℤ) (hx : ¬3∣x) (hxy : ¬3∣x^5+y^3) (r s : O)
    (hr : freyAtThree (x:K) (y:K) (incl r)=0) (hs : freyAtThree (x:K) (y:K) (incl s)=0)
    (hne : incl s≠incl r) :
    (v(incl s-incl r)=((1/2:ℚ):WithTop ℚ) ↔ red s=red r) ∧
    (v(incl s-incl r)=0 ↔ red s≠red r) := by
  have hm : red s=red r ↔ 0<v(incl s-incl r) := by
    simpa [sub_eq_zero] using hred (s-r)
  have hp : (0:WithTop ℚ)<((1/2:ℚ):WithTop ℚ) := by norm_num
  rcases frey_three_distance_values v h₃ x y hx hxy (incl r) (incl s) hr hs hne with h|h
  · have hne' : red s≠red r := fun he => (lt_irrefl (0:WithTop ℚ)) (h ▸ hm.mp he)
    simp [h,hne',ne_of_lt hp]
  · have he : red s=red r := hm.mpr (h.symm ▸ hp)
    simp [h,he,(ne_of_gt hp)]

#print axioms three_three_integral_root_reductions
#print axioms three_three_integral_root_counts
#print axioms three_distance_iff_same_residue
end BealCM
