import Mathlib

/-! Exact residue covering by a reserve whose rows have capacity at most two. -/

namespace Fleet687.Tail

/-- Give each modulus in F one residue class. -/
def Covers (S F : Finset ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ n ∈ S, ∃ p ∈ F, n % p = a p % p

/-- A rainbow matching is a collection of disjoint, monochromatic,
two-element sets. Its colors are the distinct members of D. -/
structure IsMatching (S F D : Finset ℕ) (edges : ℕ → Finset ℕ) (a : ℕ → ℕ) : Prop where
  colors : D ⊆ F
  inside : ∀ p ∈ D, edges p ⊆ S
  twice : ∀ p ∈ D, (edges p).card = 2
  monochrome : ∀ p ∈ D, ∀ n ∈ edges p, n % p = a p % p
  separated : (↑D : Set ℕ).PairwiseDisjoint edges

/-- Assign each covered point to one covering modulus. Its two-element
fibers give a matching with at least the excess over the reserve size. -/
theorem matching_of_cover {S F : Finset ℕ}
    (atMostTwo : ∀ p ∈ F, ∀ r : ℕ, (S.filter (fun n => n % p = r % p)).card ≤ 2)
    (cov : Covers S F) :
    ∃ D edges a, IsMatching S F D edges a ∧ S.card ≤ F.card + D.card := by
  classical
  obtain ⟨a, ha⟩ := cov
  let owner (n : ℕ) := if h : ∃ p ∈ F, n % p = a p % p then h.choose else 0
  have chosen (n : ℕ) (hn : n ∈ S) : owner n ∈ F ∧ n % owner n = a (owner n) % owner n := by
    have ex := ha n hn
    simpa only [owner, dif_pos ex] using ex.choose_spec
  let B (p : ℕ) := S.filter (fun n => owner n = p)
  have sub (p : ℕ) : B p ⊆ S := Finset.filter_subset _ _
  have hom (p : ℕ) {n : ℕ} (hn : n ∈ B p) : n % p = a p % p := by
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hn
    simpa only [← hp] using (chosen n hs).2
  have disj : (↑F : Set ℕ).PairwiseDisjoint B := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun n hn hm => hpq ?_
    exact (Finset.mem_filter.mp hn).2.symm.trans (Finset.mem_filter.mp hm).2
  have exhaust : F.biUnion B = S := by
    ext n
    constructor
    · intro hn
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hn
      exact sub p h
    · intro hn
      exact Finset.mem_biUnion.mpr ⟨owner n, (chosen n hn).1, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
  have small (p : ℕ) (hp : p ∈ F) : (B p).card ≤ 2 := by
    have within : B p ⊆ S.filter (fun n => n % p = a p % p) :=
      fun n hn => Finset.mem_filter.mpr ⟨sub p hn, hom p hn⟩
    exact (Finset.card_le_card within).trans (atMostTwo p hp (a p))
  let D := F.filter (fun p => (B p).card = 2)
  have hDF : D ⊆ F := Finset.filter_subset _ _
  refine ⟨D, B, a, ⟨hDF, fun p _ => sub p, fun _ hp => (Finset.mem_filter.mp hp).2,
    fun p _ _ hn => hom p hn, fun _ hp _ hq h => disj (hDF hp) (hDF hq) h⟩, ?_⟩
  calc
    S.card = ∑ p ∈ F, (B p).card := by rw [← exhaust, Finset.card_biUnion disj]
    _ ≤ ∑ p ∈ F, (1 + if (B p).card = 2 then 1 else 0) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h := small p hp
      split <;> omega
    _ = F.card + D.card := by simp [D, Finset.sum_add_distrib, Finset.sum_ite]

theorem IsMatching.union_subset {S F D : Finset ℕ} {edges : ℕ → Finset ℕ} {a : ℕ → ℕ}
    (hm : IsMatching S F D edges a) : D.biUnion edges ⊆ S := by
  intro n hn
  obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp hn
  exact hm.inside p hp he

theorem IsMatching.union_card {S F D : Finset ℕ} {edges : ℕ → Finset ℕ} {a : ℕ → ℕ}
    (hm : IsMatching S F D edges a) : (D.biUnion edges).card = D.card * 2 := by
  rw [Finset.card_biUnion hm.separated]
  calc
    (∑ p ∈ D, (edges p).card) = ∑ _p ∈ D, 2 := Finset.sum_congr rfl hm.twice
    _ = D.card * 2 := by simp

/-- Realize the matching residue on each paired color. Distinct unused
colors can cover all remaining sites whenever the cardinal inequality holds. -/
theorem cover_of_matching {S F D : Finset ℕ} {edges : ℕ → Finset ℕ} {a : ℕ → ℕ}
    (hm : IsMatching S F D edges a) (hsize : S.card ≤ F.card + D.card) : Covers S F := by
  classical
  let U := D.biUnion edges
  have hUS : U ⊆ S := hm.union_subset
  have hU : U.card = D.card * 2 := hm.union_card
  have count1 := Finset.card_sdiff_add_card_eq_card hUS
  have count2 := Finset.card_sdiff_add_card_eq_card hm.colors
  have count : Fintype.card ↥(S \ U) ≤ (F \ D).card := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset count
  let c (p : ℕ) := if p ∈ D then a p else
    ((Function.partialInv f p).map Subtype.val).getD 0
  refine ⟨c, ?_⟩
  intro n hn
  by_cases h : n ∈ U
  · obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp h
    exact ⟨p, hm.colors hp, by simpa [c, hp] using hm.monochrome p hp n he⟩
  · let u : ↥(S \ U) := ⟨n, Finset.mem_sdiff.mpr ⟨hn, h⟩⟩
    obtain ⟨hF, hD⟩ := Finset.mem_sdiff.mp (hf ⟨u, rfl⟩)
    refine ⟨f u, hF, ?_⟩
    have heq : c (f u) = n := by
      simp only [c, if_neg hD, Function.partialInv_left f.injective u]
      rfl
    rw [heq]

/-- A complete cover exists exactly when the reserve count plus a
rainbow matching covers the required cardinality. -/
theorem cover_iff_rainbow {S F : Finset ℕ}
    (atMostTwo : ∀ p ∈ F, ∀ r : ℕ, (S.filter (fun n => n % p = r % p)).card ≤ 2) :
    Covers S F ↔ ∃ D edges a, IsMatching S F D edges a ∧ S.card ≤ F.card + D.card :=
  ⟨matching_of_cover atMostTwo, fun ⟨_, _, _, hm, h⟩ => cover_of_matching hm h⟩

/-- Cardinalities of rainbow matchings for the given reserve. -/
def matchingSizes (S F : Finset ℕ) : Set ℕ :=
  {k | ∃ D edges a, IsMatching S F D edges a ∧ D.card = k}

/-- The empty matching exists, and all matching sizes are at most the
number of moduli. Thus a largest matching always exists. -/
theorem largest_matching (S F : Finset ℕ) :
    IsGreatest (matchingSizes S F) (sSup (matchingSizes S F)) := by
  have hn : (matchingSizes S F).Nonempty := by
    refine ⟨0, ∅, (fun _ => ∅), (fun _ => 0), ?_, rfl⟩
    constructor <;> simp
  have hb : BddAbove (matchingSizes S F) := by
    refine ⟨F.card, ?_⟩
    rintro k ⟨D, edges, a, hm, rfl⟩
    exact Finset.card_le_card hm.colors
  exact ⟨Nat.sSup_mem hn hb, fun _ h => le_csSup hb h⟩

/-- The sharp maximum of the number of simultaneously coverable sites
is the minimum of the site count and the reserve count plus the
maximum rainbow matching size. -/
theorem maximum_coverage {S F : Finset ℕ}
    (atMostTwo : ∀ p ∈ F, ∀ r : ℕ, (S.filter (fun n => n % p = r % p)).card ≤ 2) :
    IsGreatest {k : ℕ | ∃ T ⊆ S, Covers T F ∧ T.card = k}
      (min S.card (F.card + sSup (matchingSizes S F))) := by
  classical
  have high := largest_matching S F
  constructor
  · obtain ⟨D, edges, a, hm, hk⟩ := high.1
    let U := D.biUnion edges
    have sub : U ⊆ S := hm.union_subset
    have hU : U.card = D.card * 2 := hm.union_card
    have hDF := Finset.card_le_card hm.colors
    have hMS : U.card ≤ S.card := Finset.card_le_card sub
    let K := min S.card (F.card + sSup (matchingSizes S F))
    have hUK : U.card ≤ K := le_min hMS (by omega)
    obtain ⟨T, hUT, hTS, hT⟩ := Finset.exists_subsuperset_card_eq sub hUK (min_le_left _ _)
    have restricted : IsMatching T F D edges a :=
      ⟨hm.colors, fun p hp n hn => hUT (Finset.mem_biUnion.mpr ⟨p, hp, hn⟩),
        hm.twice, hm.monochrome, hm.separated⟩
    refine ⟨T, hTS, cover_of_matching restricted ?_, hT⟩
    rw [hT, hk]
    exact min_le_right _ _
  · rintro k ⟨T, hTS, cov, rfl⟩
    apply le_min (Finset.card_le_card hTS)
    have small (p : ℕ) (hp : p ∈ F) (r : ℕ) :
        (T.filter (fun n => n % p = r % p)).card ≤ 2 := by
      have inc : T.filter (fun n => n % p = r % p) ⊆ S.filter (fun n => n % p = r % p) := by
        intro n hn
        obtain ⟨h, e⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hTS h, e⟩
      exact (Finset.card_le_card inc).trans (atMostTwo p hp r)
    obtain ⟨D, edges, a, hm, h⟩ := matching_of_cover small cov
    have lifted : IsMatching S F D edges a :=
      ⟨hm.colors, fun p hp n hn => hTS (hm.inside p hp hn),
        hm.twice, hm.monochrome, hm.separated⟩
    exact h.trans (Nat.add_le_add_left (high.2 ⟨D, edges, a, lifted, rfl⟩) _)

/-- Distinct surviving points in a fixed odd-prime class and a fixed
parity are separated by at least twice that prime. -/
theorem double_spacing {p i j : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (hij : i < j) (sameParity : i ≡ j [MOD 2]) (samePrime : i ≡ j [MOD p]) :
    2 * p ≤ j - i := by
  have cp := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne)
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hij)
    (cp.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hij.le).mp sameParity)
      ((Nat.modEq_iff_dvd' hij.le).mp samePrime))

theorem three_span {p i j k : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hij : i < j) (hjk : j < k)
    (parityIJ : i ≡ j [MOD 2]) (parityJK : j ≡ k [MOD 2])
    (rowIJ : i ≡ j [MOD p]) (rowJK : j ≡ k [MOD p]) : 4 * p ≤ k - i := by
  have := double_spacing hp hne hij parityIJ rowIJ
  have := double_spacing hp hne hjk parityJK rowJK
  omega

#print axioms cover_iff_rainbow
#print axioms maximum_coverage
#print axioms three_span

end Fleet687.Tail
