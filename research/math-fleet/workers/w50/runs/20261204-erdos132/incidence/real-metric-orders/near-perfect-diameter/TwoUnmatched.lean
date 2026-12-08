import NearPerfectMatching
import NearPerfectCircle
import TwoUnmatchedBudget

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry (opposite_distance_sum outside_full_palette_impossible)

private theorem cycle_antipodes {T : Finset Plane} {O : Plane} {D : ℝ}
    (circle : ∀ p∈T, dist p O=D/2) (covered : ∀ p∈T, ∃ q∈T, dist p q=D) :
    ∀ p∈T, O+O-p∈T := by
  intro p hp
  obtain ⟨q,hq,diam⟩ := covered p hp
  have h := opposite_distance_sum q p O
  rw [dist_comm q p,diam,circle p hp,circle q hq] at h
  have zero : dist q (O+O-p)^2=0 := by nlinarith only [h]
  have eq : q=O+O-p := dist_eq_zero.mp (by simpa using zero)
  exact eq ▸ hq

/-- Two unmatched sites and a matched pair with no diameter edge to another
    matched pair already force the canonical two rare distances.  Extra diameter
    edges from either unmatched site are allowed. -/
theorem two_unmatched_clean_large (S : Finset Plane) (m : ℕ) (many : 5≤m) (size : S.card=2*m+2)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D)
    (i : Fin m) (clean : ∀ b (t : Fin m × Bool), t.1≠i → dist (a (i,b)) (a t)≠D) :
    2≤(rareDistances S).card := by
  classical
  by_contra! fail
  obtain ⟨budget,count,dp⟩ := two_extra_budget (by omega) size D a inside pairs upper (by omega)
  obtain ⟨O,circle⟩ := common_circle D a inside pairs upper budget i clean
  let T := ends a
  have sub : T⊆S := ends_subset inside
  have tsize : T.card=2*m := ends_card a
  have other : (S\T).card=2 := by rw [Finset.card_sdiff_of_subset sub,size,tsize]; omega
  have away : ∃ x∈S\T, x≠O := by
    by_contra! same
    have subset : S\T ⊆ {O} := fun y hy => Finset.mem_singleton.mpr (same y hy)
    have low := Finset.card_le_card subset
    simp only [Finset.card_singleton] at low
    omega
  obtain ⟨x,hx,outside⟩ := away
  obtain ⟨xS,xT⟩ := Finset.mem_sdiff.mp hx
  let A := (spectrum S).image (fun c : ℝ => c^2)
  have square_inj : Set.InjOn (fun c : ℝ => c^2) (spectrum S : Set ℝ) := by
    intro u hu v hv eq
    have up := Erdos132.CollinearRare.realized_pos hu
    have vp := Erdos132.CollinearRare.realized_pos hv
    have factor : (u-v)*(u+v)=0 := by nlinarith only [eq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (ne_of_gt (add_pos up vp)))
  have acard : A.card=m := (Finset.card_image_of_injOn square_inj).trans count
  have realized (p q : Plane) (ps : p∈S) (qs : q∈S) (ne : p≠q) : dist p q∈spectrum S :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨ps,qs,ne⟩,rfl⟩
  have ne : a (i,false)≠a (i,true) := fun eq => Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have diam : D∈spectrum S := (pairs i) ▸ realized _ _ (inside _) (inside _) ne
  have double : 2*(D/2)=D := by ring
  have top : (2*(D/2))^2 ∈ A := by rw [double]; exact Finset.mem_image_of_mem _ diam
  have positive (d : ℝ) (hd : d∈A) : 0<d := by
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
    exact sq_pos_of_pos (Erdos132.CollinearRare.realized_pos hc)
  have maximum (d : ℝ) (hd : d∈A) : d≤(2*(D/2))^2 := by
    rw [double]
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨p,q⟩,pq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ps,qs,_⟩ := Finset.mem_offDiag.mp pq
    exact (sq_le_sq₀ dist_nonneg dp.le).mpr (upper p ps q qs)
  exact outside_full_palette_impossible T O x (D/2) m many (by linarith) tsize outside
    circle (cycle_antipodes circle (covered_ends pairs)) A acard top positive maximum
    (fun p hp q hq neq => Finset.mem_image_of_mem _ (realized p q (sub hp) (sub hq) neq))
    (fun p hp => Finset.mem_image_of_mem _ (realized p x (sub hp) xS (fun eq => xT (eq ▸ hp))))

theorem two_unmatched_clean (S : Finset Plane) (m : ℕ) (size : S.card=2*m+2) (many : 5≤S.card)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D)
    (i : Fin m) (clean : ∀ b (t : Fin m × Bool), t.1≠i → dist (a (i,b)) (a t)≠D) :
    2≤(rareDistances S).card := by
  by_cases large : 5≤m
  · exact two_unmatched_clean_large S m large size D a inside pairs upper i clean
  by_cases small : S.card≤8
  · exact Erdos132.SmallCardinalities.five_through_eight S many small
  · exact (Erdos132.NineTenComplete.nine_and_ten.2 S (by omega)).2

/-- Only diameters between matched endpoints count in this criterion. There is
    no restriction on diameters involving either of the two outside sites. -/
theorem two_unmatched_sparse_internal (S : Finset Plane) (m : ℕ) (size : S.card=2*m+2)
    (many : 5≤S.card) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (sparse : 2*pairMultiplicity (ends a) D < 3*m) :
    2≤(rareDistances S).card := by
  obtain ⟨i,clean⟩ := clean_pins_of_double_lt_triple D a (end_mem a) pairs sparse
  exact two_unmatched_clean S m size many D a inside pairs upper i clean

/-- The clean pair exists whenever at most two actual diameters lie outside the
    prescribed matching. In particular this includes the pure diameter matching. -/
theorem two_unmatched_few_diameters (S : Finset Plane) (m : ℕ) (size : S.card=2*m+2)
    (many : 5≤S.card) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (few : pairMultiplicity S D≤m+2) :
    2≤(rareDistances S).card := by
  by_cases large : 5≤m
  · obtain ⟨i,clean⟩ := clean_pins large D a inside pairs few
    exact two_unmatched_clean_large S m large size D a inside pairs upper i clean
  by_cases small : S.card≤8
  · exact Erdos132.SmallCardinalities.five_through_eight S many small
  · exact (Erdos132.NineTenComplete.nine_and_ten.2 S (by omega)).2

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.two_unmatched_sparse_internal
#print axioms Erdos132.NearPerfectMatching.two_unmatched_clean_large
#print axioms Erdos132.NearPerfectMatching.two_unmatched_clean
#print axioms Erdos132.NearPerfectMatching.two_unmatched_few_diameters
