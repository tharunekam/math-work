import W863FlagGeometry
import W863ProductCutoff

/-! A continuous deformation from the admissible flag locus of a pair of projective
spaces into the union of products of coordinate planes of total dimension at most k. -/

namespace W863ProductDeformation

open OMA.S_wp_hodge_conjecture W863FlagGeometry W863ProductCutoff
open W863LinearPlanes W863ProjectorFamily

abbrev Board (n m : ℕ) := Full n × Full m

noncomputable def threshold {n m : ℕ} (k : ℕ) (x : Board n m) : ℝ :=
  cutoff k (prefix x.1.val) (prefix x.2.val)

theorem continuous_threshold {n m : ℕ} (k : ℕ) : Continuous (threshold (n := n) (m := m) k) :=
  continuous_cutoff k _ _ (fun i => (continuous_prefix i).comp (continuous_subtype_val.comp continuous_fst))
    (fun j => (continuous_prefix j).comp (continuous_subtype_val.comp continuous_snd))

def good (n m k : ℕ) : Set (Board n m) := {x | 0 < threshold k x}

def skeleton (n m k : ℕ) : Set (Board n m) :=
  {x | ∃ p : Face n m k, x.1.val ∈ projectivize (flagPlane p.val.1) ∧
    x.2.val ∈ projectivize (flagPlane p.val.2)}

def forget {E : Type*} [TopologicalSpace E] (S : Set E) : C(S, E) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem mem_good_iff {n m : ℕ} (k : ℕ) (x : Board n m) (z : Coordinates n) (w : Coordinates m)
    (ez : projPt z = x.1.val) (ew : projPt w = x.2.val) :
    x ∈ good n m k ↔ ∃ p : Face n m k,
      (∃ i : Fin (n + 1), i.val ≤ p.val.1.val ∧ z i ≠ 0) ∧
      (∃ j : Fin (m + 1), j.val ≤ p.val.2.val ∧ w j ≠ 0) := by
  change 0 < cutoff k (prefix x.1.val) (prefix x.2.val) ↔ _
  rw [positive_iff]
  simp only [← ez, ← ew, prefix_pos_iff, Fin.val_succ, Nat.lt_succ_iff]

/-- Every pair in the positive-cutoff locus moves continuously to the skeleton,
with the entire motion inside the product. The face chosen at the endpoint may depend on the pair. -/
theorem deformation (n m k : ℕ) :
    ∃ r : C(good n m k, skeleton n m k), ContinuousMap.Homotopic (forget (good n m k))
      ((forget (skeleton n m k)).comp r) := by
  let U := good n m k
  let x : U → Full n := fun u => u.val.1
  let y : U → Full m := fun u => u.val.2
  let τ (u : U) := threshold k u.val
  have hτ : Continuous τ := (continuous_threshold k).comp continuous_subtype_val
  have pos (u : U) : 0 < τ u := u.property
  obtain ⟨A, hA⟩ := radial_path x (continuous_fst.comp continuous_subtype_val) τ hτ pos
  obtain ⟨B, hB⟩ := radial_path y (continuous_snd.comp continuous_subtype_val) τ hτ pos
  let M : C(unitInterval × U, Board n m) :=
    ⟨fun s => (A s, B s), A.continuous.prodMk B.continuous⟩
  have start (u : U) : M (0, u) = (forget (good n m k)) u := by
    apply Prod.ext
    · apply Subtype.ext
      let z := lift _ (x u)
      have hs := lift_spec _ (x u)
      exact (hA 0 u z hs.2.1 hs.2.2).trans
        ((congrArg projPt (weighted_zero _ _ z)).trans hs.2.2)
    · apply Subtype.ext
      let w := lift _ (y u)
      have hs := lift_spec _ (y u)
      exact (hB 0 u w hs.2.1 hs.2.2).trans
        ((congrArg projPt (weighted_zero _ _ w)).trans hs.2.2)
  have finish (u : U) : M (1, u) ∈ skeleton n m k := by
    obtain ⟨p, ha, hb⟩ := endpoint_bound k (prefix (x u).val) (prefix (y u).val)
      (prefix_monotone _) (prefix_monotone _)
    let z := lift _ (x u)
    let w := lift _ (y u)
    have hs := lift_spec _ (x u)
    have ht := lift_spec _ (y u)
    have nz : weighted (x u).val 1 (τ u) z ≠ 0 := by
      rw [← hs.2.2]
      exact weighted_ne_zero z hs.2.1 1 (pos u)
    have nw : weighted (y u).val 1 (τ u) w ≠ 0 := by
      rw [← ht.2.2]
      exact weighted_ne_zero w ht.2.1 1 (pos u)
    exact ⟨p, ⟨_, weighted_one_mem _ _ z _ ha, nz, (hA 1 u z hs.2.1 hs.2.2).symm⟩,
      ⟨_, weighted_one_mem _ _ w _ hb, nw, (hB 1 u w ht.2.1 ht.2.2).symm⟩⟩
  let r : C(U, skeleton n m k) :=
    ⟨fun u => ⟨M (1, u), finish u⟩, (M.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk finish⟩
  exact ⟨r, ⟨{ toFun := M, continuous_toFun := M.continuous, map_zero_left := start,
    map_one_left := fun _ => rfl }⟩⟩

end W863ProductDeformation
