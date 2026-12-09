import W868Draft.ReducedFiniteRetract
import W868Draft.FiniteUltrafilterSupport
import W868Draft.FiniteChangeOddCover

/-!
# ReducedOddSupport

A countable cover of reduced graph products whose factor edges have uniformly bounded odd support.
-/

namespace W868.ReducedGraphs

open Filter W868.UltrafilterSupport

/-- A reduced product of graphs over a finite coefficient group has a countable
triangle-free edge cover whenever the factors' edges have uniformly bounded
odd support. The proper filter and the number of factors are arbitrary. -/
theorem reduced_odd_support_cover {I C : Type*} {V : I → Type*} [AddGroup C] [Finite C]
    (F : Filter I) [F.NeBot] (G : ∀ i, SimpleGraph (V i)) (v : ∀ i, V i → ℕ →₀ C)
    (bound : ℕ) (edges : ∀ i x y, (G i).Adj x y →
      Odd (v i x-v i y).support.card ∧ (v i x-v i y).support.card ≤ bound) :
    Erdos595.IsCountableUnionOfTriangleFree (reduced F G) := by
  classical
  obtain ⟨U,extend⟩ := Ultrafilter.exists_le F
  let J := Germ (U : Filter I) ℕ
  let sample (x : F.Product V) (q : J) (i : I) := v i (representative F x i) (coordRep U q i)
  let value (x : F.Product V) (q : J) := (finite_value U (sample x q)).choose
  have limit (x : F.Product V) (q : J) : ∀ᶠ i in U, sample x q i = value x q :=
    (finite_value U _).choose_spec
  apply W868.OddSupport.cover_of_finite_odd_disagreement (reduced F G) value
  intro x y xy
  let changed (i : I) := (v i (representative F x i) - v i (representative F y i)).support
  have edgeU : ∀ᶠ i in U, (G i).Adj (representative F x i) (representative F y i) :=
    Filter.Eventually.filter_mono extend xy
  have good : ∀ᶠ i in U, Odd (changed i).card ∧ (changed i).card ≤ bound :=
    edgeU.mono (fun i hi => edges i _ _ hi)
  let size (i : I) : Fin (bound+1) := ⟨min (changed i).card bound,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  obtain ⟨r,stable⟩ := finite_value U size
  have exactSize : ∀ᶠ i in U, (changed i).card = r.val := by
    filter_upwards [good,stable] with i hi eq
    simpa only [size,Nat.min_eq_left hi.2] using congrArg Fin.val eq
  obtain ⟨i,hOdd,eq⟩ := (good.and exactSize).exists
  have odd : Odd r.val := eq ▸ hOdd.1
  obtain ⟨s,card,mem⟩ := finite_support U changed r.val exactSize
  refine ⟨s,by simpa only [card] using odd,?_⟩
  intro q
  have test (i : I) : coordRep U q i ∈ changed i ↔ sample x q i ≠ sample y q i := by
    simp [changed,sample,Finsupp.mem_support_iff,Finsupp.sub_apply,sub_eq_zero]
  rw [mem]
  constructor
  · intro there same
    obtain ⟨i,hi,hx,hy⟩ := (there.and ((limit x q).and (limit y q))).exists
    exact (test i).mp hi (hx.trans (same.trans hy.symm))
  · intro different
    filter_upwards [limit x q,limit y q] with i hx hy
    exact (test i).mpr (fun eq => different (hx.symm.trans (eq.trans hy)))

end W868.ReducedGraphs

#print axioms W868.ReducedGraphs.reduced_odd_support_cover
