import lemmas.EndpointWeightCore7759
import EndpointScale
import DyadicShellIdentity7759

/-!
# Exact transport from endpoint lists to the original finite sets

This identifies the positive lists, cardinalities, and integer square-root
weights of `EndpointWeightCore7759` with the unchanged W906 endpoint code.
The consistency and mark predicates agree by definition. The final recurrence
identity identifies the finite cumulative count with `EndpointScale.aggregate`.

Mathematical provenance: W96 / W906 endpoint weights, session 3727's original
code predicates, and the released 6b31 dyadic regularity argument.
Session: sess-20261211-2243-7759.

These are exact finite equalities at every natural horizon, including zero.
No analytic regularity assumption or registered Erdős conclusion is added.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace EndpointFinsetBridge7759

universe u

open Finset

/-- Both modules use the original, identical consistency predicate. -/
theorem consistent_eq (b : Nat → Nat) :
    EndpointGapInvolution.Consistent b = Erdos1191.EndpointTriangle.Consistent b := rfl

/-- Both modules use the original, identical endpoint mark predicate. -/
theorem mark_eq (b : Nat → Nat) (x : Nat) :
    EndpointGapInvolution.Mark b x = Erdos1191.EndpointTriangle.Mark b x := rfl

/-- The positive list labels are precisely the original inclusive interval. -/
theorem positiveLabels_toFinset (N : Nat) :
    (EndpointWeightCore7759.positiveLabels N).toFinset = Finset.Icc 1 N := by
  ext d
  simp only [List.mem_toFinset, EndpointWeightCore7759.mem_positiveLabels, Finset.mem_Icc]
  omega

/-- The list enumeration and the original finite set contain the same marks. -/
theorem markPrefix_toFinset (b : Nat → Nat) (N : Nat) :
    (EndpointWeightCore7759.markPrefix b N).toFinset =
      Erdos1191.EndpointTriangle.markPrefix b N := by
  classical
  ext x
  rw [List.mem_toFinset, EndpointWeightCore7759.mem_markPrefix,
    Erdos1191.EndpointTriangle.in_prefix]
  constructor
  · rintro ⟨hp, hn, hm⟩
    exact ⟨⟨by omega, hn⟩, hm⟩
  · rintro ⟨⟨hp, hn⟩, hm⟩
    exact ⟨by omega, hn, hm⟩

/-- Passing a list without repetitions to a finite set preserves its length. -/
theorem toFinset_card_of_nodup {α : Type u} [DecidableEq α] (xs : List α) :
    xs.Nodup → xs.toFinset.card = xs.length := by
  induction xs with
  | nil => intro _; simp
  | cons a xs ih =>
      intro hx
      have hn := List.nodup_cons.mp hx
      have ha : a ∉ xs.toFinset := by
        simpa only [List.mem_toFinset] using hn.1
      have hins : (a :: xs).toFinset = insert a xs.toFinset := by
        ext x
        simp only [List.mem_toFinset, List.mem_cons, Finset.mem_insert]
      simp [hins, ha, ih hn.2]

/-- Passing a list without repetitions to a finite set preserves each Nat sum. -/
theorem sum_toFinset_of_nodup {α : Type u} [DecidableEq α]
    (xs : List α) (w : α → Nat) :
    xs.Nodup → (xs.map w).sum = ∑ x ∈ xs.toFinset, w x := by
  induction xs with
  | nil => intro _; simp
  | cons a xs ih =>
      intro hx
      have hn := List.nodup_cons.mp hx
      have ha : a ∉ xs.toFinset := by
        simpa only [List.mem_toFinset] using hn.1
      have hins : (a :: xs).toFinset = insert a xs.toFinset := by
        ext x
        simp only [List.mem_toFinset, List.mem_cons, Finset.mem_insert]
      simp [hins, ha, ih hn.2]

/-- The list population is exactly the cardinality in the original code. -/
theorem population_eq_card (b : Nat → Nat) (N : Nat) :
    EndpointWeightCore7759.population b N =
      (Erdos1191.EndpointTriangle.markPrefix b N).card := by
  classical
  simpa only [EndpointWeightCore7759.population, markPrefix_toFinset] using
    (toFinset_card_of_nodup (EndpointWeightCore7759.markPrefix b N)
      (EndpointWeightCore7759.markPrefix_nodup b N)).symm

/-- The actual label sum is the unchanged endpoint value, with no lost terms. -/
theorem endpointMass_eq_value (b : Nat → Nat) (N : Nat) :
    EndpointWeightCore7759.endpointMass b N = Erdos1191.EndpointTriangle.value b N := by
  calc
    EndpointWeightCore7759.endpointMass b N =
        ∑ d ∈ (EndpointWeightCore7759.positiveLabels N).toFinset,
          EndpointWeightCore7759.weight N (b d) :=
      sum_toFinset_of_nodup (EndpointWeightCore7759.positiveLabels N)
        (fun d => EndpointWeightCore7759.weight N (b d))
        (EndpointWeightCore7759.positiveLabels_nodup N)
    _ = Erdos1191.EndpointTriangle.value b N := by
      rw [positiveLabels_toFinset]
      rfl

/-- The actual list mark weight is the original square-root sum on the marks. -/
theorem markWeight_eq_sum (b : Nat → Nat) (N : Nat) :
    EndpointWeightCore7759.markWeight b N =
      ∑ x ∈ Erdos1191.EndpointTriangle.markPrefix b N, Nat.sqrt (N / x) := by
  classical
  calc
    EndpointWeightCore7759.markWeight b N =
        ∑ x ∈ (EndpointWeightCore7759.markPrefix b N).toFinset,
          EndpointWeightCore7759.weight N x :=
      sum_toFinset_of_nodup (EndpointWeightCore7759.markPrefix b N)
        (EndpointWeightCore7759.weight N) (EndpointWeightCore7759.markPrefix_nodup b N)
    _ = ∑ x ∈ Erdos1191.EndpointTriangle.markPrefix b N, Nat.sqrt (N / x) := by
      rw [markPrefix_toFinset]
      rfl

/-- At each power-of-four horizon, the list population is the original count. -/
theorem population_pow_eq_count (b : Nat → Nat) (k : Nat) :
    EndpointWeightCore7759.population b (4 ^ k) = Erdos1191.EndpointScale.count b k :=
  population_eq_card b (4 ^ k)

/-- The two cumulative counts have the same initial value and recurrence. -/
theorem cumulative_eq_aggregate (b : Nat → Nat) (k : Nat) :
    DyadicShellIdentity7759.cumulative (fun j => Erdos1191.EndpointScale.count b j) k =
      Erdos1191.EndpointScale.aggregate b k := by
  induction k with
  | zero =>
      simp [DyadicShellIdentity7759.cumulative, Erdos1191.EndpointScale.aggregate]
  | succ k ih =>
      change 2 * DyadicShellIdentity7759.cumulative
          (fun j => Erdos1191.EndpointScale.count b j) k +
        Erdos1191.EndpointScale.count b (k + 1) = Erdos1191.EndpointScale.aggregate b (k + 1)
      rw [ih, Erdos1191.EndpointScale.step]
      exact Nat.add_comm _ _

/-- The recurrence computed from the list populations is the same aggregate. -/
theorem cumulative_population_eq_aggregate (b : Nat → Nat) (k : Nat) :
    DyadicShellIdentity7759.cumulative
        (fun j => EndpointWeightCore7759.population b (4 ^ j)) k =
      Erdos1191.EndpointScale.aggregate b k := by
  have hf : (fun j => EndpointWeightCore7759.population b (4 ^ j)) =
      (fun j => Erdos1191.EndpointScale.count b j) :=
    funext (fun j => population_pow_eq_count b j)
  rw [hf]
  exact cumulative_eq_aggregate b k

/-- Explicit list-sum form of the same aggregate, retaining the initial term. -/
theorem weighted_population_sum_eq_aggregate (b : Nat → Nat) (k : Nat) :
    ((List.range (k + 1)).map
      (fun j => EndpointWeightCore7759.population b (4 ^ j) * 2 ^ (k - j))).sum =
      Erdos1191.EndpointScale.aggregate b k :=
  (DyadicShellIdentity7759.cumulative_eq_sum
    (fun j => EndpointWeightCore7759.population b (4 ^ j)) k).symm.trans
      (cumulative_population_eq_aggregate b k)

end EndpointFinsetBridge7759
