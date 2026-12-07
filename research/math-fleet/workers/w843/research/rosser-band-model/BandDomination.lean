import BandForward
import BandMomentsBound
import CutSets
import BandNormalization

namespace Fleet687.Rosser

variable {ι : Type*} [DecidableEq ι]

private theorem prefix_eq_finset (v : ι → ℝ) (xs : List ι) (unique : xs.Nodup) :
    prefixProduct v xs = ∏ i ∈ xs.toFinset, v i := by
  induction xs with
  | nil => simp [prefixProduct]
  | cons p rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    have outside : p ∉ rest.toFinset := by simpa using fresh
    simpa only [prefixProduct, List.toFinset_cons, Finset.prod_insert outside] using
      congrArg (v p * ·) (ih distinct)

private theorem sum_unique_image {α β : Type*} [DecidableEq β] (xs : List α)
    (image : α → β) (f : α → ℝ) (w : β → ℝ) (unique : (xs.map image).Nodup)
    (value : ∀ a ∈ xs, f a=w (image a)) :
    (xs.map f).sum = ∑ b ∈ (xs.map image).toFinset, w b := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    have outside : image a ∉ (rest.map image).toFinset := by simpa using fresh
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert outside]
    exact congrArg₂ (·+·) (value a (List.mem_cons_self ..))
      (ih distinct (fun b hb => value b (List.mem_cons_of_mem _ hb)))

/-- Exact positive Rosser transfer through one constant-charge prime band is
dominated by the factorial recurrence, with the true first-discard gate. -/
theorem forward_band_bound (stop : Bool) (gate : Gate) (charge : ι → ℕ)
    (v : ι → ℝ) (finish : Bool → ℕ → ℝ) (c : ℕ) (ps : List ι)
    (flat : ∀ p ∈ ps, charge p=c) (distinct : ps.Nodup) (parity : Bool) (cost : ℕ)
    {S : ℝ} (nonneg : ∀ p, 0≤v p) (mass : ∑ p ∈ ps.toFinset, v p ≤ S)
    (finishPos : ∀ next amount, 0≤finish next amount) :
    forward stop gate charge v finish ps parity cost ≤
      ∑ k ∈ Finset.range (ps.toFinset.card+1), (S^k / k.factorial) *
        (if ∀ i : Fin k, bandHit stop gate parity cost c (i.val+1)=false then
           finish (afterSelections parity k) (cost+k*c) else 0) := by
  classical
  let terms := retained stop gate charge ps parity cost
  let image : List ι → Finset ι := List.toFinset
  let family := (terms.map image).toFinset
  let g (k : ℕ) := if ∀ i : Fin k, bandHit stop gate parity cost c (i.val+1)=false
    then finish (afterSelections parity k) (cost+k*c) else 0
  have gpos (k : ℕ) : 0 ≤ g k := by
    dsimp only [g]
    split
    · exact finishPos _ _
    · exact le_refl _
  have subset : ∀ T ∈ family, T ⊆ ps.toFinset := by
    intro T member
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    intro p hp
    exact List.mem_toFinset.mpr
      ((retained_sublist stop gate charge ps parity cost ht).subset (List.mem_toFinset.mp hp))
  have values (t : List ι) (ht : t ∈ terms) :
      termPay charge v finish t parity cost = (∏ i ∈ image t, v i)*g (image t).card := by
    have sub := retained_sublist stop gate charge ps parity cost ht
    have nd := sub.nodup distinct
    have passes : ∀ i : Fin t.length, bandHit stop gate parity cost c (i.val+1)=false :=
      fun i => retained_in_constant_band stop gate charge c ps flat parity cost ht
        (i.val+1) (by omega) (by omega)
    change termPay charge v finish t parity cost = (∏ i ∈ t.toFinset, v i)*g t.toFinset.card
    rw [termPay_constant charge v finish c t (fun p hp => flat p (sub.subset hp)),
      prefix_eq_finset v t nd, List.toFinset_card_of_nodup nd]
    exact congrArg ((∏ i ∈ t.toFinset, v i)* ·) (by simp [g, passes])
  calc
    _ = (terms.map (fun t => termPay charge v finish t parity cost)).sum :=
      forward_eq_terms stop gate charge v finish ps parity cost
    _ = ∑ T ∈ family, (∏ i ∈ T, v i)*g T.card :=
      sum_unique_image terms image _ _ (retained_set_unique stop gate charge ps distinct parity cost) values
    _ ≤ _ := ranked_family_bound ps.toFinset family v g nonneg gpos subset mass

theorem weightSum_eq_prime_sum (v : ι → ℝ) (ps : List ι) (distinct : ps.Nodup) :
    weightSum v ps = ∑ i ∈ ps.toFinset, v i := by
  induction ps with
  | nil => simp [weightSum]
  | cons p rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have outside : p ∉ rest.toFinset := by simpa using fresh
    simp only [weightSum, List.toFinset_cons, Finset.sum_insert outside, ih tail]

/-- The entire first-discard error of a homogeneous band is at most one
factorial moment times its inverse union-bound density. -/
theorem cut_band_bound (stop : Bool) (gate : Gate) (charge : ι → ℕ)
    (v : ι → ℝ) (c : ℕ) (ps : List ι) (flat : ∀ p ∈ ps, charge p=c)
    (distinct : ps.Nodup) (parity : Bool) (cost k : ℕ)
    (first : FirstHit (bandHit stop gate parity cost c) k)
    {S : ℝ} (positive : ∀ p, 0 ≤ v p ∧ v p < 1)
    (mass : ∑ p ∈ ps.toFinset, v p ≤ S) (small : S<1) :
    boundary stop gate charge v ps parity cost / remaining v ps ≤
      (S^k / k.factorial) * (1/(1-S)) := by
  classical
  let terms := cuts stop gate charge ps parity cost
  let image (t : Cut ι) := t.1.toFinset
  let family := (terms.map image).toFinset
  let w (T : Finset ι) := ∏ p ∈ T, v p
  have unique : (terms.map image).Nodup := by
    simpa only [List.map_map, Function.comp_def, terms, image] using
      cut_sets_nodup stop gate charge ps distinct parity cost
  have contained : family ⊆ ps.toFinset.powersetCard k := by
    intro T member
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have subset := cut_sublist stop gate charge ps parity cost h
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro p hp
      exact List.mem_toFinset.mpr (subset.subset (List.mem_toFinset.mp hp))
    · change t.1.toFinset.card=k
      rw [List.toFinset_card_of_nodup (subset.nodup distinct)]
      exact (cut_in_constant_band stop gate charge c ps flat parity cost h).unique first
  have point (t : Cut ι) (ht : t ∈ terms) :
      prefixProduct v t.1 * remaining v t.2 / remaining v ps ≤
        w (image t) * (1/(1-S)) := by
    obtain ⟨front, original, _⟩ := cut_has_front stop gate charge ps parity cost ht
    have m : weightSum v (front++t.2)≤S := by
      rw [← original, weightSum_eq_prime_sum v ps distinct]
      exact mass
    have whole := normalize_at_band v positive t.1 [] front t.2 [] m small
    have nd := (cut_sublist stop gate charge ps parity cost ht).nodup distinct
    simpa only [List.nil_append,List.append_nil,← original,remaining,div_one,
      prefix_eq_finset v t.1 nd,w,image] using whole
  calc
    _ ≤ (terms.map (fun t => w (image t)*(1/(1-S)))).sum :=
      normalized_boundary_le stop gate charge v ps parity cost _ point
    _ = (∑ T ∈ family, w T)*(1/(1-S)) := by
      rw [Finset.sum_mul]
      exact sum_unique_image terms image _ _ unique (fun _ _ => rfl)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (distinct_rank_bound ps.toFinset family v k (fun p => (positive p).1) contained mass)
      (one_div_nonneg.mpr (sub_nonneg.mpr small.le))

/-- Exact concatenation identity. Discards in the first band retain every
later unprocessed density factor. Surviving prefixes carry the later error
as the terminal payoff of their positive transfer. -/
theorem boundary_forward_append (stop : Bool) (gate : Gate) (charge : ι → ℕ)
    (v : ι → ℝ) (xs ys : List ι) (parity : Bool) (cost : ℕ) :
    boundary stop gate charge v (xs++ys) parity cost =
      boundary stop gate charge v xs parity cost * remaining v ys +
      forward stop gate charge v (boundary stop gate charge v ys) xs parity cost := by
  induction xs generalizing parity cost with
  | nil => simp [boundary,forward]
  | cons p rest ih =>
    simp only [List.cons_append,boundary,forward,ih]
    by_cases fire : (!parity == stop && gate (cost+charge p) (charge p))=true
    · simp only [if_pos fire, remaining_append]
      ring
    · simp only [if_neg fire]
      ring

end Fleet687.Rosser

#print axioms Fleet687.Rosser.forward_band_bound
#print axioms Fleet687.Rosser.cut_band_bound
#print axioms Fleet687.Rosser.boundary_forward_append
#print axioms Fleet687.Rosser.weightSum_eq_prime_sum
