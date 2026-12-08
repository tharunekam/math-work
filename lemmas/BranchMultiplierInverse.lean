import BranchMultiplierInterval
import BranchReverseDecoder

/-! Finite reconstruction of multiplier words, in endpoint-to-start order.
For a path ending one below a multiple, the final multiplier divides both
the total product and the previous deficit. -/
namespace BranchMultiplierInverse

open BranchPathGain BranchMultiplierInterval
open BranchReverseDecoder (decode defect decode_complete)

def word (path : List Step) : List Nat := (path.map factor).reverse

theorem word_prod (path : List Step) : (word path).prod = total path := by
  induction path with
  | nil => rfl
  | cons s ss ih =>
    simpa [word, List.prod_append, total, word] using
      congrArg (fun n => n * factor s) ih

private theorem defect_append_edge (xs : List Nat) (m : Nat) :
    defect (xs ++ [m]) = xs.prod + defect xs := by
  induction xs with
  | nil => simp [defect]
  | cons a xs ih =>
    simp only [List.cons_append, defect, ih, List.prod_cons, Nat.mul_add]
    omega

theorem word_defect (path : List Step) : defect (word path) = deficit path := by
  induction path with
  | nil => rfl
  | cons s ss ih =>
    change defect ((s :: ss).map factor).reverse = _
    rw [List.map_cons, List.reverse_cons, defect_append_edge]
    change (word ss).prod + defect (word ss) = total ss + deficit ss
    rw [word_prod, ih]

theorem word_admissible (path : List Step) : ∀ m ∈ word path, 2 ≤ m ∧ 2 ∣ m := by
  intro m hm
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
  refine ⟨two_le_factor s, ?_⟩
  refine ⟨2 ^ s.jump * (s.sideExcess + 1), ?_⟩
  simp only [factor, multiplier, Nat.pow_succ]
  ac_rfl

theorem total_length_lower (path : List Step) : 2 ^ path.length ≤ total path := by
  induction path with
  | nil => decide
  | cons s ss ih =>
    simpa [total, Nat.pow_succ] using Nat.mul_le_mul ih (two_le_factor s)

theorem word_mem_decode (path : List Step) {p fuel : Nat} (hp : 0 < p)
    (hlen : path.length ≤ fuel) :
    word path ∈ decode fuel (total path) (total path * p - endpoint p path) := by
  have eqn := endpoint_add_deficit path hp
  have sub : total path * p - endpoint p path = deficit path := by omega
  rw [sub, ← word_defect, ← word_prod]
  apply decode_complete (word path) fuel
  · simpa [word] using hlen
  · exact word_admissible path

/-- Only five total multipliers are compatible with the two observed
endpoints. Width and intermediate vertices are free. -/
def seedCandidates : List (List Nat) :=
  (List.range 5).flatMap fun i =>
    let M := 796320 + i
    decode 19 M (M * 183593 - 146198757377)

def seedWords : List (List Nat) :=
  [[474, 2, 20, 42], [474, 6, 2, 2, 70], [474, 14, 2, 60], [474, 42, 40]]

private theorem seed_candidates_checked : ∀ w ∈ seedCandidates, w ∈ seedWords := by decide

/-- Every even-multiplier path with the given endpoints, of arbitrary
length, has one of these four words. -/
theorem seed_word_cases (s : Step) (ss : List Step)
    (hE : endpoint 183593 (s :: ss) = 146198757377) : word (s :: ss) ∈ seedWords := by
  let path := s :: ss
  obtain ⟨lo, hi⟩ := endpoint_bounds s ss (p := 183593) (by decide)
  rw [hE] at lo hi
  change total path * 183592 < 146198757377 at lo
  change 146198757377 < total path * 183593 at hi
  have lower : 796320 ≤ total path := by omega
  have upper : total path ≤ 796324 := by omega
  have lowpow := total_length_lower path
  have short : path.length ≤ 19 := by
    by_cases small : path.length ≤ 19
    · exact small
    have large : 20 ≤ path.length := by omega
    have huge : (2 : Nat)^20 ≤ 2^path.length := Nat.pow_le_pow_right (by decide) large
    change 1048576 ≤ 2^path.length at huge
    omega
  have inside := word_mem_decode path (p := 183593) (by decide) short
  change endpoint 183593 path = 146198757377 at hE
  rw [hE] at inside
  apply seed_candidates_checked
  apply List.mem_flatMap.mpr
  refine ⟨total path - 796320, List.mem_range.mpr (by omega), ?_⟩
  simpa [show 796320 + (total path - 796320) = total path by omega] using inside

/-- Conversely, all four words occur at the observed endpoints. The jump
encodes one less than the 2-adic valuation; the side excess is one less
than the odd part of the multiplier. -/
theorem seed_words_realized : ∀ w ∈ seedWords, ∃ path : List Step,
    word path = w ∧ endpoint 183593 path = 146198757377 := by
  intro w h
  simp [seedWords] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨[⟨0,20⟩, ⟨1,4⟩, ⟨0,0⟩, ⟨0,236⟩], by decide⟩
  · exact ⟨[⟨0,34⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,2⟩, ⟨0,236⟩], by decide⟩
  · exact ⟨[⟨1,14⟩, ⟨0,0⟩, ⟨0,6⟩, ⟨0,236⟩], by decide⟩
  · exact ⟨[⟨2,4⟩, ⟨0,20⟩, ⟨0,236⟩], by decide⟩


private theorem first_multiplier {s : Step} {ss : List Step} {w : List Nat}
    (h : word (s :: ss) = w) : some (factor s) = w.reverse.head? := by
  simp [← h, word]

/-- The three alternate words introduce a proper factor of the first
ancestor. Thus even these three local exclusions force the entire path. -/
theorem seed_word_of_three_exclusions (s : Step) (ss : List Step)
    (hE : endpoint 183593 (s :: ss) = 146198757377)
    (h5 : ¬ 5 ∣ next s 183593) (h11 : ¬ 11 ∣ next s 183593)
    (h71 : ¬ 71 ∣ next s 183593) : word (s :: ss) = [474, 42, 40] := by
  have h := seed_word_cases s ss hE
  simp only [seedWords, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · have first : some (factor s) = some 42 := first_multiplier h
    change ¬ 5 ∣ factor s * 183593 - 1 at h5
    rw [Option.some.inj first] at h5
    exact (h5 (by decide)).elim
  · have first : some (factor s) = some 70 := first_multiplier h
    change ¬ 11 ∣ factor s * 183593 - 1 at h11
    rw [Option.some.inj first] at h11
    exact (h11 (by decide)).elim
  · have first : some (factor s) = some 60 := first_multiplier h
    change ¬ 71 ∣ factor s * 183593 - 1 at h71
    rw [Option.some.inj first] at h71
    exact (h71 (by decide)).elim
  · exact h

/-- It suffices that the first ancestor has only trivial natural-number
divisors, as holds for every prime. No assumption on later vertices is needed. -/
theorem seed_word_of_irreducible_first (s : Step) (ss : List Step)
    (hE : endpoint 183593 (s :: ss) = 146198757377)
    (hdiv : ∀ d, d ∣ next s 183593 → d = 1 ∨ d = next s 183593) :
    word (s :: ss) = [474, 42, 40] := by
  have mul := Nat.mul_le_mul_right 183593 (two_le_factor s)
  have large : 71 < next s 183593 := by
    change 71 < factor s * 183593 - 1
    omega
  have excluded (d : Nat) (lo : 1 < d) (hi : d ≤ 71) : ¬ d ∣ next s 183593 := by
    intro h
    rcases hdiv d h with one | whole <;> omega
  exact seed_word_of_three_exclusions s ss hE
    (excluded 5 (by decide) (by decide)) (excluded 11 (by decide) (by decide))
    (excluded 71 (by decide) (by decide))

end BranchMultiplierInverse
