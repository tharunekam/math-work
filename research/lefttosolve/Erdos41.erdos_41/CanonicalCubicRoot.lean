module

public import OMAReductions.R_Erdos41_erdos_41_R2
public import FrontierCanonicalCounterexample
public import CubicLimitCounterexample
public import StructuralUpstream

@[expose] public section
namespace Erdos41.CanonicalCubicRoot

open Filter Set OMA.R_Erdos41_erdos_41_R2

/-- Direct link from the precise upstream statement to the canonical
least-child frontier. The enumeration estimates come from the canonical R2
reduction by @mucoucah. The infinite path uses only the exact bitset tree. -/
theorem root_iff_frontier :
    (type_of% @Erdos41.erdos_41) ↔ ∀D : Nat, ∃n : Nat,
      FrontierCandidates.empty (fun i => D*i^3) n 0 []=true := by
  classical
  constructor
  · intro root D
    by_contra no
    have live : FrontierViability.Viable (fun i => D*i^3) 0 [] := by
      intro n
      cases bit : FrontierCandidates.empty (fun i => D*i^3) n 0 [] with
      | false => rfl
      | true => exact False.elim (no ⟨n,bit⟩)
    obtain ⟨f,ordered,limits,b3⟩ := (FrontierCanonicalCounterexample.exact _).mp live
    have hf : StrictMono f := fun i j lt => ordered i j lt
    have hB : Erdos41.NtupleCondition (range f) 3 := (Erdos41.list_B3_iff_upstream _).mp b3
    have hi : (range f).Infinite := Set.infinite_range_of_injective hf.injective
    have hD : D≤(D+1)^3 := by nlinarith [Nat.zero_le (D^2), Nat.zero_le (D^3)]
    have hb : ∀ᶠ i : Nat in atTop, f i≤((D+1)*(i+1))^3 := by
      apply Filter.Eventually.of_forall
      intro i
      rw [mul_pow]
      exact (limits i).trans (Nat.mul_le_mul_right _ hD)
    have hp := liminf_pos_of_scaled_count hB (3*(D+1)) (by positivity)
      (scaled_count_of_enumeration_le_cube hf (D+1) hb)
    exact hp.ne' (root _ hB hi)
  · intro obstruction A hB hi
    by_contra hz
    obtain ⟨d,_,hd⟩ := (liminf_ne_zero_iff_cubic_enumeration hB hi).mp hz
    obtain ⟨k,hk⟩ := eventually_atTop.mp hd
    let f := Nat.nth (·∈A)
    have hf : StrictMono f := Nat.nth_strictMono hi
    let D := max (d^3) (f k)
    have limit (i : Nat) : f i≤D*(i+1)^3 := by
      by_cases high : k≤i
      · have h := hk i high
        rw [mul_pow] at h
        exact h.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
      · have low : f i≤D := (hf.monotone (Nat.le_of_not_ge high)).trans (le_max_right _ _)
        exact low.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have rangeEq : range f=A := Nat.range_nth_of_infinite hi
    have multiset : Erdos41.NtupleCondition (range f) 3 := rangeEq.symm ▸ hB
    have listB : PrefixTransplant.B3 (fun a => ∃i,f i=a) :=
      (Erdos41.list_B3_iff_upstream _).mpr multiset
    have live := (FrontierCanonicalCounterexample.exact (fun i => D*i^3)).mpr
      ⟨f,fun _ _ lt => hf lt,limit,listB⟩
    obtain ⟨n,dead⟩ := obstruction D
    have hit := live n
    simp [dead] at hit

/-- The canonical counterexample and the attained rational finite optimizer
give an arithmetical statement of the exact root proposition. -/
theorem root_iff_rational_growth :
    (type_of% @Erdos41.erdos_41) ↔ ∀D : Nat, ∃n : Nat,
      D*FrontierRationalMinimax.common n<FrontierMinimax.numerator (FrontierRationalMinimax.common n) n :=
  root_iff_frontier.trans FrontierRationalMinimax.unbounded_iff

/-- A failure of the original conjecture would have a B₃ witness whose
coordinates are pointwise eventual values of explicit finite searches. -/
theorem failure_iff_limit_counterexample :
    (¬(type_of% @Erdos41.erdos_41)) ↔ ∃D,CubicLimitCounterexample.ExistsAt D :=
  (not_congr root_iff_frontier).trans CubicLimitCounterexample.failure_iff

end Erdos41.CanonicalCubicRoot
#print axioms Erdos41.CanonicalCubicRoot.root_iff_frontier
#print axioms Erdos41.CanonicalCubicRoot.root_iff_rational_growth
#print axioms Erdos41.CanonicalCubicRoot.failure_iff_limit_counterexample
