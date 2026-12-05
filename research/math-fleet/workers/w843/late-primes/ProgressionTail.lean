import FormalConjectures.ErdosProblems.«687»
import TailMatching

/-! A necessary rainbow-matching inequality for every thin subprogression of a covered interval. -/

namespace Fleet687.Progression

open Fleet687.Tail

/-- After removing the prime classes through z, retain just one finite
progression of surviving sites. -/
noncomputable def survivors (a : ℕ → ℕ) (z L H M c : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc L H).filter fun n =>
    n % M = c % M ∧ ¬ ∃ p ≤ z, p.Prime ∧ n % p = a p % p

def reserve (z x : ℕ) : Finset ℕ := (Finset.Ioc z x).filter Nat.Prime

/-- Three sites in the same progression and the same reserve row span
at least twice the product of the coprime moduli. -/
theorem at_most_two {S : Finset ℕ} {L H M c p r : ℕ} (coprime : M.Coprime p) (bounds : ∀ n ∈ S, L ≤ n ∧ n ≤ H)
    (stripe : ∀ n ∈ S, n ≡ c [MOD M]) (short : H-L < 2*(M*p)) :
    (S.filter (fun n => n % p = r % p)).card ≤ 2 := by
  classical
  let B := S.filter (fun n => n % p = r % p)
  have gap {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B) (uv : u < v) : M*p ≤ v-u := by
    obtain ⟨us, ur⟩ := Finset.mem_filter.mp hu
    obtain ⟨vs, vr⟩ := Finset.mem_filter.mp hv
    have um : u ≡ v [MOD M] := (stripe u us).trans (stripe v vs).symm
    have up : u ≡ v [MOD p] := ur.trans vr.symm
    have both := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨um, up⟩
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt uv) ((Nat.modEq_iff_dvd' uv.le).mp both)
  have triple {i j k : ℕ} (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B)
      (ij : i < j) (jk : j < k) : False := by
    have left := (bounds i (Finset.mem_filter.mp hi).1).1
    have right := (bounds k (Finset.mem_filter.mp hk).1).2
    have first := gap hi hj ij
    have second := gap hj hk jk
    omega
  change B.card ≤ 2
  by_contra! large
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := Finset.two_lt_card_iff.mp large
  rcases lt_or_gt_of_ne ij with hij | hji
  · rcases lt_or_gt_of_ne jk with hjk | hkj
    · exact triple hi hj hk hij hjk
    · rcases lt_or_gt_of_ne ik with hik | hki
      · exact triple hi hk hj hik hkj
      · exact triple hk hi hj hki hij
  · rcases lt_or_gt_of_ne ik with hik | hki
    · exact triple hj hi hk hji hik
    · rcases lt_or_gt_of_ne jk with hjk | hkj
      · exact triple hj hk hi hjk hki
      · exact triple hk hj hi hkj hji

/-- A complete residue cover enforces the exact matching bound on each
sufficiently thin progression, at every intermediate sieve cutoff. -/
theorem covered_progression_bound {x y z L H M c : ℕ} (a : ℕ → ℕ)
    (cover : ∀ n ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p])
    (start : 1 ≤ L) (finish : H ≤ y)
    (coprime : ∀ p ∈ reserve z x, M.Coprime p)
    (short : ∀ p ∈ reserve z x, H-L < 2*(M*p)) :
    (survivors a z L H M c).card ≤ (reserve z x).card +
      sSup (matchingSizes (survivors a z L H M c) (reserve z x)) := by
  classical
  let S := survivors a z L H M c
  let F := reserve z x
  have site {n : ℕ} (hn : n ∈ S) :
      (L ≤ n ∧ n ≤ H) ∧ n % M = c % M ∧ ¬ ∃ p ≤ z, p.Prime ∧ n % p = a p % p := by
    obtain ⟨inside, stripe, misses⟩ := Finset.mem_filter.mp hn
    exact ⟨Finset.mem_Icc.mp inside, stripe, misses⟩
  have tail : Covers S F := by
    refine ⟨a, ?_⟩
    intro n hn
    obtain ⟨inside, _, misses⟩ := site hn
    obtain ⟨p, px, pr, e⟩ := cover n (Finset.mem_Icc.mpr ⟨start.trans inside.1, inside.2.trans finish⟩)
    have zp : z < p := by
      by_contra! pz
      exact misses ⟨p, pz, pr, e⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨zp, px⟩, pr⟩, e⟩
  have two (p : ℕ) (pF : p ∈ F) (r : ℕ) :
      (S.filter (fun n => n % p = r % p)).card ≤ 2 := by
    exact at_most_two (coprime p pF) (fun n hn => (site hn).1)
      (fun n hn => (site hn).2.1) (short p pF)
  obtain ⟨D, edges, values, hm, size⟩ := matching_of_cover two tail
  have max := (largest_matching S F).2 (show D.card ∈ matchingSizes S F from ⟨D, edges, values, hm, rfl⟩)
  exact size.trans (Nat.add_le_add_left max F.card)

/-- Local progression certificates may depend on the early sieve. A certificate
for every early assignment rules out a full prime cover of length y. -/
theorem no_cover_of_progressions {x y z : ℕ}
    (certificates : ∀ a : ℕ → ℕ, ∃ L H M c : ℕ, 1 ≤ L ∧ H ≤ y ∧ 0 < M ∧
      (∀ p ∈ reserve z x, M.Coprime p) ∧ (∀ p ∈ reserve z x, H-L < 2*(M*p)) ∧
      (reserve z x).card + sSup (matchingSizes (survivors a z L H M c) (reserve z x)) <
        (survivors a z L H M c).card) : ¬ Green46.IsCoveredByResidues x y := by
  rintro ⟨a, covered⟩
  obtain ⟨L, H, M, c, start, finish, _step, coprime, short, fails⟩ := certificates a
  exact (Nat.not_lt_of_ge (covered_progression_bound (c := c) a covered start finish coprime short)) fails

/-- Noncoverability of a length gives a strict bound for the maximum.
The prefix argument also treats y = 0. -/
theorem Y_lt_of_noncover {x y : ℕ} (miss : ¬ Green46.IsCoveredByResidues x y) :
    Erdos687.Y x < y := by
  by_contra! hy
  have attained : Green46.IsCoveredByResidues x (Erdos687.Y x) := by
    let A := {k : ℕ | Green46.IsCoveredByResidues x k}
    change sSup A ∈ A
    apply Nat.sSup_mem
    · exact ⟨0, fun _ => 0, by simp⟩
    · exact ⟨primorial x, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
  obtain ⟨a, h⟩ := attained
  apply miss
  exact ⟨a, fun n hn => h n (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hy⟩)⟩

/-- A surviving site for a fixed choice of all small-prime residues. -/
def survivesThrough (a : ℕ → ℕ) (z y n : ℕ) : Prop :=
  n ∈ Finset.Icc 1 y ∧ ¬ ∃ q ≤ z, q.Prime ∧ n ≡ a q [MOD q]

/-- With one prime left, universal local obstructions are lossless. A
pair with unequal residues is a complete witness for each small-prime assignment. -/
theorem no_cover_iff_last_prime_split {x z y p : ℕ} (zp : z < p) (px : p ≤ x)
    (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p) :
    (¬ Green46.IsCoveredByResidues x y) ↔
    ∀ a : ℕ → ℕ, ∃ u v : ℕ, survivesThrough a z y u ∧ survivesThrough a z y v ∧
      ¬ u ≡ v [MOD p] := by
  classical
  constructor
  · intro miss a
    by_contra noPair
    apply miss
    by_cases existsSite : ∃ k, survivesThrough a z y k
    · obtain ⟨k, hk⟩ := existsSite
      let b := fun q : ℕ => if q = p then k else a q
      refine ⟨b, ?_⟩
      intro n inside
      by_cases early : ∃ q ≤ z, q.Prime ∧ n ≡ a q [MOD q]
      · obtain ⟨q, qz, hq, eq⟩ := early
        have diff : q ≠ p := by omega
        exact ⟨q, qz.trans (zp.le.trans px), hq, by simpa only [b, if_neg diff] using eq⟩
      · have eq : n ≡ k [MOD p] := by
          by_contra neq
          exact noPair ⟨n, k, ⟨inside, early⟩, hk, neq⟩
        exact ⟨p, px, prime, by simpa only [b, if_pos rfl] using eq⟩
    · refine ⟨a, ?_⟩
      intro n inside
      have early : ∃ q ≤ z, q.Prime ∧ n ≡ a q [MOD q] := by
        by_contra noEarly
        exact existsSite ⟨n, inside, noEarly⟩
      obtain ⟨q, qz, hq, eq⟩ := early
      exact ⟨q, qz.trans (zp.le.trans px), hq, eq⟩
  · intro split
    rintro ⟨a, cover⟩
    obtain ⟨u, v, hu, hv, neq⟩ := split a
    have last {n : ℕ} (h : survivesThrough a z y n) : n ≡ a p [MOD p] := by
      obtain ⟨q, qx, hq, eq⟩ := cover n h.1
      have zq : z < q := by
        by_contra! qz
        exact h.2 ⟨q, qz, hq, eq⟩
      obtain rfl := only q qx hq zq
      exact eq
    exact neq ((last hu).trans (last hv).symm)

#print axioms Y_lt_of_noncover
#print axioms no_cover_iff_last_prime_split
#print axioms at_most_two
#print axioms covered_progression_bound
#print axioms no_cover_of_progressions

end Fleet687.Progression
