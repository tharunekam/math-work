import NearPerfectConcyclic
import Mathlib.Analysis.Convex.Independent

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical RealInnerProductSpace
open OMA.S_erdos_132 (rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

/-- The diameter mate q exposes p by the linear functional v ↦ ⟪p−q,v⟫.
    The positive squared distance to any other site gives strict separation. -/
theorem covered_convexIndependent {T : Finset Plane} {D : ℝ}
    (upper : ∀ p∈T, ∀ q∈T, dist p q≤D)
    (covered : ∀ p∈T, ∃ q∈T, dist p q=D) :
    ConvexIndependent ℝ ((↑) : (T : Set Plane) → Plane) := by
  classical
  apply convexIndependent_set_iff_notMem_convexHull_sdiff.mpr
  intro p hp inHull
  obtain ⟨q,hq,diam⟩ := covered p hp
  let f : Plane →ₗ[ℝ] ℝ := innerₗ Plane (p-q)
  have linear : IsLinearMap ℝ (fun v => f v) := ⟨map_add f,fun t v => map_smul f t v⟩
  have support (v : Plane) (hv : v∈T) (vp : v≠p) : f v<f p := by
    have identity : 2*(f p-f v)=dist p q^2-dist v q^2+dist v p^2 := by
      simp only [f,innerₗ_apply_apply,inner_sub_left,dist_eq_norm,norm_sub_sq_real,real_inner_self_eq_norm_sq]
      rw [real_inner_comm p q,real_inner_comm v q,real_inner_comm p v]
      ring
    have dp : 0≤D := diam ▸ dist_nonneg
    have sq := (sq_le_sq₀ dist_nonneg dp).mpr (upper v hv q hq)
    rw [diam] at identity
    linarith only [identity,sq,sq_pos_of_pos (dist_pos.mpr vp)]
  have smaller : (T : Set Plane)\{p} ⊆ {v | f v<f p} := by
    intro v h
    exact support v h.1 (fun eq => h.2 (Set.mem_singleton_iff.mpr eq))
  have bad : f p<f p := (convexHull_min smaller (convex_halfSpace_lt linear (f p))) inHull
  exact (lt_irrefl _) bad

/-- These are exactly the hypotheses and the negated conclusion of the
    concyclicity consequence of Fishburn's 1995 extremal convex-polygon theorem.
    The classification conclusion is negated in the resulting counterexample. -/
theorem two_unmatched_counterexample_core (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+2) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (scarce : (rareDistances S).card≤1) :
    (ends a).card=2*m ∧ ConvexIndependent ℝ ((↑) : (ends a : Set Plane) → Plane) ∧
      (spectrum (ends a)).card=m ∧ ¬∃ (O : Plane) (R : ℝ), ∀ p∈ends a, dist p O=R := by
  classical
  obtain ⟨_,count,_⟩ := two_extra_budget (by omega) size D a inside pairs upper scarce
  have sub := ends_subset inside
  have cap : ∀ p∈ends a, ∀ q∈ends a, dist p q≤D := fun p hp q hq => upper p (sub hp) q (sub hq)
  have covered := covered_ends pairs
  refine ⟨ends_card a,covered_convexIndependent cap covered,?_,?_⟩
  · have lo := Erdos132.DiametralSites.linear_bound cap covered
    rw [Erdos132.DiametralSites.rare_eq_spectrum cap covered,ends_card] at lo
    have inc : spectrum (ends a)⊆spectrum S := by
      intro c hc
      obtain ⟨⟨p,q⟩,pq,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨pt,qt,ne⟩ := Finset.mem_offDiag.mp pq
      exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨sub pt,sub qt,ne⟩,rfl⟩
    have hi := Finset.card_le_card inc
    omega
  · rintro ⟨O,R,circle⟩
    have result := two_unmatched_concyclic_large S m many size D a inside pairs upper O R circle
    omega

/-- An explicit interface for a proof of extremal convex concyclicity.
    Its input may be supplied by any proof about the matched endpoints. -/
theorem two_unmatched_of_extremal_concyclic (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+2) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D)
    (classify : ∀ T : Finset Plane, T.card=2*m →
      ConvexIndependent ℝ ((↑) : (T : Set Plane) → Plane) → (spectrum T).card=m →
        ∃ (O : Plane) (R : ℝ), ∀ p∈T, dist p O=R) : 2≤(rareDistances S).card := by
  by_contra! fail
  obtain ⟨n,conv,hues,none⟩ := two_unmatched_counterexample_core S m many size D a inside pairs upper (by omega)
  exact none (classify (ends a) n conv hues)

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.covered_convexIndependent
#print axioms Erdos132.NearPerfectMatching.two_unmatched_counterexample_core
#print axioms Erdos132.NearPerfectMatching.two_unmatched_of_extremal_concyclic
