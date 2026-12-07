import TwoPhaseCircle
import CirclePhase
import FiveModSixGrid
import NormalizedObserver
import ElevenCircleConclusion
import SeventeenCircleConclusion

namespace Erdos132.FiveModSixCircle
open Finset CircleRootEnclosure OldSpokeCosines
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

/-- At every ambient order 6k+5, seven or more, a circle carrying at least
4k+3 sites forces two rare physical distances. The statement includes the
boundary 3h=2n−1 below strict two thirds. -/
theorem two_rare {A B : Finset Plane} {o : Plane} {r : ℝ} {k : ℕ}
    (sub : B⊆A) (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (hk : 1≤k) (n : A.card=6*k+5) (dense : 4*k+3≤B.card) :
    2≤(rareDistances A).card := by
  classical
  by_cases one : k=1
  · exact ElevenCircleConclusion.two_rare sub (by omega) (by omega) positive circle
  by_cases two : k=2
  · exact SeventeenCircleConclusion.two_rare sub (by omega) (by omega) positive circle
  by_contra! few
  have rare : (rareDistances A).card≤1 := by omega
  have palette:=FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(rareDistances A).card+A.card/2 at palette
  have norms : ∃t : ℕ, ∃ht : 0<t, B.card≤t ∧ t≤A.card ∧ ∃u : ℂˣ, ‖(u:ℂ)‖=r ∧
      B⊆TwoPhaseCircle.grid t ht o u ∧ spectrum B=spectrum (TwoPhaseCircle.grid t ht o u) := by
    rcases TwoPhaseCircle.dichotomy sub (by omega) (by omega) positive circle rare with first|second
    · exact first
    · obtain ⟨m,hm,_,bound,u,v,_,_,dis,cover,_,_⟩:=second
      have room:=card_le_card cover
      rw [card_union_of_disjoint dis,TwoPhaseCircle.grid_card,TwoPhaseCircle.grid_card] at room
      omega
  obtain ⟨t,ht,old,top,u,ur,cover,same⟩:=norms
  have count : (spectrum B).card=t/2 := by
    rw [same];exact DenseRegularPolygon.number ht o u.ne_zero
  have smaller : spectrum B⊆spectrum A := by
    intro d hd
    obtain ⟨⟨x,y⟩,off,eq⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,eq⟩
  have all (p : Plane) (hp : p∈A) : p=o ∨ dist p o=r := by
    by_contra! fail
    have missing : p∉B := fun h=>fail.2 ((dist_comm p o).trans (circle p h))
    have off : dist o p≠r := by simpa only [dist_comm o p] using fail.2
    have charge:=OldSpokeLower.charging sub cover circle hp missing fail.1
    rw [card_sdiff_of_subset smaller,count] at charge
    have hit := OldSpokeCosines.grid_of_hit_count ht u.ne_zero cover (x:=p) (by omega)
    let w:=relative o p/(u:ℂ)
    have nonzero : w≠0 := by
      apply div_ne_zero _ u.ne_zero
      intro eq
      have dist_eq:=relative_norm o p
      rw [eq,norm_zero] at dist_eq
      exact fail.1 (dist_eq_zero.mp dist_eq.symm).symm
    have outside : ‖w‖≠1 := by
      dsimp only [w]
      rw [norm_div,relative_norm,ur]
      intro eq
      exact off (((div_eq_iff positive.ne').mp eq).trans (one_mul r))
    have limited : t≤51 := by
      apply CirclePhase.order_from_hits ht (matches t w) ‖w‖ w.arg
        (norm_pos_iff.mpr nonzero) outside (Complex.neg_pi_lt_arg w).le (Complex.arg_le_pi w) _ hit
      intro j hj
      obtain ⟨e,_,he,eq⟩:=(mem_filter.mp hj).2
      exact ⟨e,he,eq⟩
    have noC : p≠chart (chart.symm o) := by simpa only [chart.apply_symm_apply] using fail.1
    have noR : dist p (chart (chart.symm o))≠‖(u:ℂ)‖ := by simpa only [chart.apply_symm_apply,ur] using fail.2
    have labels (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) : dist x y∈spectrum A :=
      mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
    obtain ⟨z,hz,S,x,len,sites,nc,oc,lc,edges,spokes⟩:=
      NormalizedObserver.extract sub ht (chart.symm o) (u:ℂ) u.ne_zero cover (spectrum A) labels hp noC noR
    exact FiveModSixGrid.no_observer hk (by omega) limited (by omega) hz S (by omega)
      x nc oc len (by omega) edges spokes
  exact few.not_ge (PublishedCircleCenter.two_rare A o r (by omega) all)

theorem residue {A B : Finset Plane} {o : Plane} {r : ℝ} (sub : B⊆A) (positive : 0<r)
    (circle : ∀y∈B,dist o y=r) (n : 11≤A.card) (modulus : A.card%6=5)
    (dense : 2*A.card/3≤B.card) : 2≤(rareDistances A).card :=
  two_rare sub positive circle (k:=A.card/6) (by omega) (by omega) (by omega)

end Erdos132.FiveModSixCircle
#print axioms Erdos132.FiveModSixCircle.two_rare
#print axioms Erdos132.FiveModSixCircle.residue
