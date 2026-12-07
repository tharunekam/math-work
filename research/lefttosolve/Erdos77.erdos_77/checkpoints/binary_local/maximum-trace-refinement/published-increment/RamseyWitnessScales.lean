import RamseyMaximalTrace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77SplitTrace

open Finset SimpleGraph

open scoped Classical in
noncomputable def witnesses {V : Type*} (G : SimpleGraph V) (M : Finset V) (s : ℕ) : Finset (Finset V) :=
  M.powerset.filter (fun P => G.IsNClique s P)

open scoped Classical in
noncomputable def supported {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M P : Finset V) : Finset V :=
  (Finset.univ \ M).filter (fun v => ∀ x∈P,G.Adj v x)

/-- The complete common outside neighborhood of each old witness has
the precise one-color residual Ramsey cap, for any simultaneous increase. -/
theorem witness_support_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (M P : Finset V)
    (k i b : ℕ) (red : G.CliqueFree (k+i)) (blue : Gᶜ.CliqueFree b) (cl : G.IsNClique (k-1) P) :
    (supported G M P).card ≤ classicalRamsey (i+1) b-1 := by
  classical
  apply Erdos77Finite.card_le_ramsey_pred G (supported G M P) (i+1) b _ blue
  apply Erdos77Common.no_clique_subset_common
    (red.mono (show k+i≤k-1+(i+1) by omega)) cl
  intro x hx v hv
  exact ((Finset.mem_filter.mp hv).2 x hx).symm

open scoped Classical in
/-- Bound the whole outside order by the actual counts of nearly
maximal monochromatic cliques in any inclusion-maximal old avoiding set.
This handles arbitrary, possibly unequal jumps in the two coordinates. -/
theorem witness_cover_all_scales {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Finset V)
    (k l i j : ℕ) (old : AvoidsOn G M k l)
    (maximal : ∀ v∉M,¬AvoidsOn G (insert v M) k l)
    (red : G.CliqueFree (k+i)) (blue : Gᶜ.CliqueFree (l+j)) :
    (Finset.univ \ M).card ≤ (witnesses G M (k-1)).card*(classicalRamsey (i+1) (l+j)-1) +
      (witnesses Gᶜ M (l-1)).card*(classicalRamsey (j+1) (k+i)-1) := by
  classical
  let F:=witnesses G M (k-1)
  let H:=witnesses Gᶜ M (l-1)
  let R:=F.biUnion (supported G M)
  let B:=H.biUnion (supported Gᶜ M)
  have cover : Finset.univ \ M ⊆ R∪B := by
    intro v hv
    rcases outside_old_witness G M k l old maximal v (Finset.mem_sdiff.mp hv).2 with
      ⟨P,hP,cP,adj⟩|⟨Q,hQ,cQ,adj⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨P,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP,cP⟩,Finset.mem_filter.mpr ⟨hv,adj⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨Q,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ,cQ⟩,Finset.mem_filter.mpr ⟨hv,adj⟩⟩)
  have redBound : R.card≤F.card*(classicalRamsey (i+1) (l+j)-1) :=
    Finset.card_biUnion_le_card_mul F (supported G M) _ (fun P hp =>
      witness_support_bound G M P k i (l+j) red blue (Finset.mem_filter.mp hp).2)
  have orig : Gᶜᶜ.CliqueFree (k+i) := by simpa only [compl_compl] using red
  have blueBound : B.card≤H.card*(classicalRamsey (j+1) (k+i)-1) :=
    Finset.card_biUnion_le_card_mul H (supported Gᶜ M) _ (fun Q hq =>
      witness_support_bound Gᶜ M Q l j (k+i) blue orig (Finset.mem_filter.mp hq).2)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le R B).trans
    (Nat.add_le_add redBound blueBound))

/-- An old set with no red or blue K_s has at most binom(|M|,s-1)
old top witnesses in both colors together when s≥3. A set of size≥2
cannot be a clique of both graph and complement. -/
theorem two_color_witness_count {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (s : ℕ) (hs : 3≤s) :
    (witnesses G M (s-1)).card + (witnesses Gᶜ M (s-1)).card ≤ M.card.choose (s-1) := by
  classical
  let F:=witnesses G M (s-1)
  let H:=witnesses Gᶜ M (s-1)
  have disj : Disjoint F H := by
    apply Finset.disjoint_left.mpr
    intro P hp hq
    have hit : G.IsNClique (s-1) P := (Finset.mem_filter.mp hp).2
    have opp : Gᶜ.IsNClique (s-1) P := (Finset.mem_filter.mp hq).2
    have big : 1<P.card := by rw [hit.card_eq]; omega
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp big
    exact (opp.isClique ha hb ne).2 (hit.isClique ha hb ne)
  have subset : F∪H ⊆ M.powersetCard (s-1) := by
    intro P hp
    rcases Finset.mem_union.mp hp with hp|hp
    · have t := Finset.mem_filter.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp t.1,t.2.card_eq⟩
    · have t := Finset.mem_filter.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp t.1,t.2.card_eq⟩
  have count := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disj,Finset.card_powersetCard] at count
  exact count

end Erdos77SplitTrace

#print axioms Erdos77SplitTrace.witness_support_bound
#print axioms Erdos77SplitTrace.witness_cover_all_scales
#print axioms Erdos77SplitTrace.two_color_witness_count
