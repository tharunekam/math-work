import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace W390Packing

/-- Restriction of a binary row to a list of sampled columns, with repetitions allowed. -/
def trace {n q : ℕ} (f : Fin q → Fin n) (r : Finset (Fin n)) : Finset (Fin q) :=
  Finset.univ.filter (fun i => f i ∈ r)

@[simp] theorem mem_trace {n q : ℕ} {f : Fin q → Fin n} {r : Finset (Fin n)} {i : Fin q} :
    i ∈ trace f r ↔ f i ∈ r := by simp [trace]

def agreements {n : ℕ} (r s : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun a => a ∈ r ↔ a ∈ s)

def hamming {n : ℕ} (r s : Finset (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)) \ agreements r s).card

theorem card_agreements {n : ℕ} (r s : Finset (Fin n)) :
    (agreements r s).card = n - hamming r s := by
  have h : (agreements r s).card ≤ n := by
    simpa using Finset.card_le_univ (agreements r s)
  rw [hamming, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]
  omega

def collisions {n : ℕ} (q : ℕ) (r s : Finset (Fin n)) : Finset (Fin q → Fin n) :=
  Finset.univ.filter (fun f => trace f r = trace f s)

/-- All sampled coordinates must be agreement columns, independently. -/
theorem card_collisions {n : ℕ} (q : ℕ) (r s : Finset (Fin n)) :
    (collisions q r s).card = (n - hamming r s) ^ q := by
  have he : collisions q r s =
      Fintype.piFinset (fun _ : Fin q => agreements r s) := by
    ext f
    simp only [collisions, agreements, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.ext_iff, mem_trace]
  simp only [he, Fintype.card_piFinset_const, card_agreements]

noncomputable def separatingSamples {m n : ℕ} (rows : Fin m → Finset (Fin n)) (q : ℕ) :
    Finset (Fin q → Fin n) := by
  classical
  exact Finset.univ.filter (fun f => Function.Injective (fun i => trace f (rows i)))

/-- The total number of column samples is at most the separating count plus the
pairwise union bound on collisions. -/
theorem column_sample_density {m n : ℕ} (rows : Fin m → Finset (Fin n)) (q d : ℕ)
    (hsep : ∀ i j, i ≠ j → d ≤ hamming (rows i) (rows j))
    : n ^ q ≤ (separatingSamples rows q).card + m ^ 2 * (n - d) ^ q := by
  classical
  let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)
  let coll := fun p : Fin m × Fin m => collisions q (rows p.1) (rows p.2)
  have hpairs : pairs.card ≤ m ^ 2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using Finset.card_le_univ pairs
  have hbad : (pairs.biUnion coll).card ≤ m ^ 2 * (n - d) ^ q := by
    calc
      (pairs.biUnion coll).card ≤ ∑ p ∈ pairs, (coll p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (n - d) ^ q := by
        apply Finset.sum_le_sum
        intro p hp
        change (collisions q (rows p.1) (rows p.2)).card ≤ _
        rw [card_collisions]
        have hdist := hsep p.1 p.2 (Finset.mem_filter.mp hp).2
        exact Nat.pow_le_pow_left (by omega) q
      _ = pairs.card * (n - d) ^ q := by simp
      _ ≤ m ^ 2 * (n - d) ^ q := Nat.mul_le_mul_right _ hpairs
  have hsub : (Finset.univ \ separatingSamples rows q) ⊆ pairs.biUnion coll := by
    intro f hf
    have hni : ¬ Function.Injective (fun i => trace f (rows i)) := by
      intro h
      exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    change ¬ ∀ ⦃i j⦄, trace f (rows i) = trace f (rows j) → i = j at hni
    push Not at hni
    obtain ⟨i, j, heq, hne⟩ := hni
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  have hb := (Finset.card_le_card hsub).trans hbad
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hb
  omega

/-- A strict union bound yields at least one separating column sample. -/
theorem exists_separating_sample {m n : ℕ} (rows : Fin m → Finset (Fin n)) (q d : ℕ)
    (hsep : ∀ i j, i ≠ j → d ≤ hamming (rows i) (rows j))
    (hsmall : m ^ 2 * (n - d) ^ q < n ^ q) :
    ∃ f : Fin q → Fin n, Function.Injective (fun i => trace f (rows i)) := by
  classical
  have h := column_sample_density rows q d hsep
  have hp : 0 < (separatingSamples rows q).card := by omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hp
  exact ⟨f, (Finset.mem_filter.mp hf).2⟩

/-- The strict Sauer–Shelah threshold yields a shattered set of exactly the requested size. -/
theorem exists_shattered_of_card {q k : ℕ} (A : Finset (Finset (Fin q)))
    (hlarge : (∑ i ∈ Finset.range k, q.choose i) < A.card) :
    ∃ S : Finset (Fin q), S.card = k ∧ A.Shatters S := by
  classical
  have hex : ∃ S ∈ A.shatterer, k ≤ S.card := by
    by_contra! hall
    let layer := fun i => (Finset.univ : Finset (Fin q)).powersetCard i
    have hsub : A.shatterer ⊆ (Finset.range k).biUnion layer := by
      intro S hS
      exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (hall S hS),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    have hb : A.card ≤ ∑ i ∈ Finset.range k, q.choose i := by
      calc
        A.card ≤ A.shatterer.card := Finset.card_le_card_shatterer A
        _ ≤ ((Finset.range k).biUnion layer).card := Finset.card_le_card hsub
        _ ≤ ∑ i ∈ Finset.range k, (layer i).card := Finset.card_biUnion_le
        _ = _ := by simp only [layer, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact (not_lt_of_ge hb) hlarge
  obtain ⟨S, hS, hk⟩ := hex
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq hk
  exact ⟨T, hcard, (Finset.mem_shatterer.mp hS).mono_right hTS⟩

/-- A shattered sample cannot repeat a column on its shattered positions. Its image
is shattered by the original rows. -/
theorem shatters_image {n q : ℕ} (f : Fin q → Fin n) (A : Finset (Finset (Fin n)))
    {S : Finset (Fin q)} (hs : (A.image (trace f)).Shatters S) :
    (S.image f).card = S.card ∧ A.Shatters (S.image f) := by
  classical
  constructor
  · apply Finset.card_image_iff.mpr
    intro i hi j hj he
    obtain ⟨t, ht, hiOnly⟩ := hs.exists_inter_eq_singleton hi
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
    have hi' : i ∈ S ∩ trace f r := by rw [hiOnly]; simp
    have hjr : f j ∈ r := he ▸ (mem_trace.mp (Finset.mem_inter.mp hi').2)
    have hjS : j ∈ S ∩ trace f r := Finset.mem_inter.mpr ⟨hj, mem_trace.mpr hjr⟩
    rw [hiOnly] at hjS
    exact (Finset.mem_singleton.mp hjS).symm
  · intro U hU
    let P := S.filter (fun i => f i ∈ U)
    have hP : P ⊆ S := Finset.filter_subset _ _
    obtain ⟨t, ht, hint⟩ := hs hP
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨r, hr, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hxS, hxr⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
      have hp : i ∈ S ∩ trace f r := Finset.mem_inter.mpr ⟨hi, mem_trace.mpr hxr⟩
      rw [hint] at hp
      exact (Finset.mem_filter.mp hp).2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hU hx)
      have hp : i ∈ P := Finset.mem_filter.mpr ⟨hi, hx⟩
      rw [← hint] at hp
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f hi,
        mem_trace.mp (Finset.mem_inter.mp hp).2⟩

/-- Well-separated rows force a shattered family of original columns. -/
theorem packing_forces_shattering {m n : ℕ} (rows : Fin m → Finset (Fin n)) (q d k : ℕ)
    (hsep : ∀ i j, i ≠ j → d ≤ hamming (rows i) (rows j))
    (hcoll : m ^ 2 * (n - d) ^ q < n ^ q)
    (hsauer : (∑ i ∈ Finset.range k, q.choose i) < m) :
    ∃ S : Finset (Fin n), S.card = k ∧ (Finset.univ.image rows).Shatters S := by
  classical
  obtain ⟨f, hf⟩ := exists_separating_sample rows q d hsep hcoll
  let A := Finset.univ.image rows
  have hcard : (A.image (trace f)).card = m := by
    simpa only [A, Finset.image_image, Function.comp_def, Finset.card_univ, Fintype.card_fin] using
      Finset.card_image_of_injective (Finset.univ : Finset (Fin m)) hf
  obtain ⟨S, hS, hsh⟩ := exists_shattered_of_card (A.image (trace f)) (by rwa [hcard])
  obtain ⟨hsize, himage⟩ := shatters_image f A hsh
  exact ⟨S.image f, hsize.trans hS, himage⟩

end W390Packing
