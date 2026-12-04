import Mathlib

/-!
# Is there a permutation `π ∈ Sₙ` with `∑_{0<k<n} 1 / (π(k)² - π(k+1)²) = 0` for each `n > 7`?

Source: https://mathoverflow.net/questions/316208 (Zhi-Wei Sun, 2018).
Credit: @jagraj28

The post asks whether, for each `n = 8, 9, …`, some permutation `π` of `{1, …, n}` satisfies
`∑_{0<k<n} 1 / (π(k)² - π(k+1)²) = 0`, and conjectures a positive answer. The post and its
comments give examples for `8 ≤ n ≤ 13`; OEIS A322099 counts such permutations (with
`π(1) < π(n)`) and is positive for `8 ≤ n ≤ 15`. The post has no answer.

Formalization notes:
* A permutation `π` of `{1, …, n}` is written as the list `[π(1), …, π(n)]`: a list that is a
  permutation of `List.range' 1 n = [1, …, n]`.
* The sum runs over consecutive pairs `(π(k), π(k+1))`, `1 ≤ k ≤ n - 1`
  (`List.zipWith` of the list with its tail), and is computed in `ℚ`. The entries are distinct
  positive integers, so no denominator is zero.
-/

namespace OMA.S_mo_316208

/-- `∑_{0<k<n} 1 / (π(k)² - π(k+1)²)` for the list `[π(1), …, π(n)]`. -/
def adjSum (l : List ℕ) : ℚ :=
  (List.zipWith (fun x y : ℕ => 1 / ((x : ℚ) ^ 2 - (y : ℚ) ^ 2)) l l.tail).sum

/-- Sun's conjecture: for every `n > 7` some permutation of `{1, …, n}` makes the sum zero. -/
theorem main : ∀ n : ℕ, 7 < n → ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ adjSum l = 0 := by
  sorry

end OMA.S_mo_316208


namespace MO316208Extension

open OMA.S_mo_316208

theorem adjSum_cons_cons (a b : ℕ) (l : List ℕ) :
    adjSum (a :: b :: l) = 1 / ((a : ℚ)^2 - (b : ℚ)^2) + adjSum (b :: l) := by
  simp [adjSum]

/-- Split a path into two paths sharing its vertex b. -/
theorem adjSum_join (left : List ℕ) (b : ℕ) (right : List ℕ) :
    adjSum (left ++ b :: right) = adjSum (left ++ [b]) + adjSum (b :: right) := by
  induction left with
  | nil => simp [adjSum]
  | cons a tail ih =>
    cases tail with
    | nil => simp [adjSum]
    | cons c tail =>
      simp only [List.cons_append, adjSum_cons_cons] at ih ⊢
      rw [ih, add_assoc]

/-- The signed reciprocal-gap totals, indexed by the sum of the two offsets. -/
noncomputable def poles : List ℕ → ℕ →₀ ℚ
  | a :: b :: l => Finsupp.single (a + b) (1 / ((a : ℚ) - b)) + poles (b :: l)
  | _ => 0

noncomputable def evaluate (t : ℕ) : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun s : ℕ => 1 / (2 * (t : ℚ) + s))

theorem translate_edge (t a b : ℕ) :
    1 / (((t + a : ℕ) : ℚ)^2 - ((t + b : ℕ) : ℚ)^2) =
      (1 / ((a : ℚ) - b)) * (1 / (2 * (t : ℚ) + (a + b : ℕ))) := by
  push_cast
  have factor : ((t : ℚ) + a)^2 - ((t : ℚ) + b)^2 =
      ((a : ℚ) - b) * (2 * (t : ℚ) + (a + b)) := by ring
  rw [factor]
  simp [mul_comm]

theorem adjSum_translate (t : ℕ) (l : List ℕ) :
    adjSum (l.map (t + ·)) = evaluate t (poles l) := by
  match l with
  | [] => simp [adjSum, poles]
  | [a] => simp [adjSum, poles]
  | a :: b :: tail =>
      rw [List.map_cons, List.map_cons, adjSum_cons_cons, translate_edge, poles, map_add]
      rw [show (t + b) :: List.map (t + ·) tail = (b :: tail).map (t + ·) by rfl,
        adjSum_translate t (b :: tail)]
      simp [evaluate]

/-- A symbolic certificate for two extensions at once, valid at every translation. -/
theorem two_paths_cancel (left right : List ℕ) (h : poles left + poles right = 0) (t : ℕ) :
    adjSum (left.map (t + ·)) + adjSum (right.map (t + ·)) = 0 := by
  rw [adjSum_translate, adjSum_translate, ← map_add, h, map_zero]

/-- Computable rational arithmetic for certification of explicit offset lists. -/
def poleAt (s : ℕ) : List ℕ → ℚ
  | a :: b :: l =>
      (if a + b = s then 1 / ((a : ℚ) - b) else 0) + poleAt s (b :: l)
  | _ => 0

def sites : List ℕ → List ℕ
  | a :: b :: l => (a + b) :: sites (b :: l)
  | _ => []

theorem poles_apply (l : List ℕ) (s : ℕ) : poles l s = poleAt s l := by
  match l with
  | [] => simp [poles, poleAt]
  | [a] => simp [poles, poleAt]
  | a :: b :: l =>
      simp [poles, poleAt, poles_apply (b :: l), Finsupp.single_apply]

theorem poleAt_zero_of_not_mem (l : List ℕ) (s : ℕ) (h : s ∉ sites l) :
    poleAt s l = 0 := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: l =>
      have e : a + b ≠ s := fun hs => h (by simp [sites, hs])
      have ht : s ∉ sites (b :: l) := fun hs => h (by simp [sites, hs])
      simp [poleAt, e, poleAt_zero_of_not_mem (b :: l) s ht]

def checkPoles (left right : List ℕ) : Bool :=
  (sites left ++ sites right).all fun s => decide (poleAt s left + poleAt s right = 0)

theorem certificate_of_check {left right : List ℕ} (h : checkPoles left right = true) :
    poles left + poles right = 0 := by
  ext s
  simp only [Finsupp.add_apply, Finsupp.zero_apply, poles_apply]
  by_cases hs : s ∈ sites left ++ sites right
  · exact of_decide_eq_true (List.all_eq_true.mp h s hs)
  · rw [List.mem_append, not_or] at hs
    simp [poleAt_zero_of_not_mem left s hs.1, poleAt_zero_of_not_mem right s hs.2]

/-- The two offset chains include their common vertices with the old path, 0 and 1. -/
structure Template (L : ℕ) where
  first : ℕ
  last : ℕ
  pre : List ℕ
  post : List ℕ
  endpoints : (first = L ∧ last = L + 1) ∨ (first = L + 1 ∧ last = L)
  covers : ((first :: pre) ++ (post ++ [last])).Perm (List.range' 2 L)
  cancels : poles ((first :: pre) ++ [0]) + poles (1 :: (post ++ [last])) = 0

/-- A zero-sum path on 1 through n whose endpoints, in order, are n−1 and n. -/
def Anchored (n : ℕ) : Prop :=
  ∃ m : List ℕ, ((n - 1) :: (m ++ [n])).Perm (List.range' 1 n) ∧
    adjSum ((n - 1) :: (m ++ [n])) = 0

theorem adjSum_reverse (l : List ℕ) : adjSum l.reverse = -adjSum l := by
  match l with
  | [] => simp [adjSum]
  | [a] => simp [adjSum]
  | a :: b :: tail =>
    have i : adjSum (tail.reverse ++ [b]) = -adjSum (b :: tail) := by
      simpa only [List.reverse_cons] using adjSum_reverse (b :: tail)
    have flip : 1 / ((b : ℚ)^2 - (a : ℚ)^2) = -(1 / ((a : ℚ)^2 - (b : ℚ)^2)) := by
      rw [← neg_sub ((a : ℚ)^2) ((b : ℚ)^2), div_neg]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [adjSum_join tail.reverse b [a], i, adjSum_cons_cons b a, adjSum_cons_cons a b, flip]
    simp [adjSum, add_comm]

theorem orient {n u v : ℕ} {m : List ℕ}
    (endpoints : (u = n - 1 ∧ v = n) ∨ (u = n ∧ v = n - 1))
    (p : (u :: (m ++ [v])).Perm (List.range' 1 n))
    (z : adjSum (u :: (m ++ [v])) = 0) : Anchored n := by
  rcases endpoints with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> subst u <;> subst v
  · exact ⟨m, p, z⟩
  · refine ⟨m.reverse, ?_, ?_⟩
    · simpa using (List.reverse_perm _).trans p
    · have e := adjSum_reverse (n :: (m ++ [n - 1]))
      simpa [z] using e

theorem adjSum_splice (p m q : List ℕ) (a b : ℕ) :
    adjSum (p ++ a :: (m ++ b :: q)) =
      adjSum (p ++ [a]) + adjSum (a :: (m ++ [b])) + adjSum (b :: q) := by
  rw [adjSum_join p a]
  simpa only [List.cons_append, add_assoc] using
    congrArg (adjSum (p ++ [a]) + ·) (adjSum_join (a :: m) b q)

theorem extend {L n : ℕ} (T : Template L) (hn : 0 < n) (w : Anchored n) :
    Anchored (n + L) := by
  cases n with
  | zero => omega
  | succ t =>
    obtain ⟨m, hm, ha⟩ := w
    simp only [Nat.succ_sub_one] at hm ha
    let p := (T.first :: T.pre).map (t + ·)
    let q := (T.post ++ [T.last]).map (t + ·)
    let old := t :: (m ++ [t + 1])
    have perm_new : (p ++ q).Perm (List.range' (1 + (t + 1)) L) := by
      have e := T.covers.map (t + ·)
      rw [List.map_append, List.map_add_range'] at e
      simpa [p, q, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using e
    have hp : (p ++ (old ++ q)).Perm (List.range' 1 (t + 1 + L)) := by
      apply (List.perm_append_comm_assoc p old q).trans
      rw [← List.range'_append_1]
      exact hm.append perm_new
    have cancel : adjSum (p ++ [t]) + adjSum ((t + 1) :: q) = 0 := by
      simpa [p, q] using two_paths_cancel _ _ T.cancels t
    have hz : adjSum (p ++ (old ++ q)) = 0 := by
      change adjSum (p ++ ((t :: (m ++ [t + 1])) ++ q)) = 0
      simp only [List.cons_append, List.append_assoc]
      rw [adjSum_splice, ha, add_zero]
      exact cancel
    apply orient (m := T.pre.map (t + ·) ++ (old ++ T.post.map (t + ·)))
      (u := t + T.first) (v := t + T.last)
    · rcases T.endpoints with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · left; constructor <;> omega
      · right; constructor <;> omega
    · simpa [p, q, List.append_assoc] using hp
    · simpa [p, q, List.append_assoc] using hz

/-- An offset certificate and L consecutive anchored bases close the infinite tail. -/
theorem assemble {L : ℕ} (hL : 0 < L) (T : Template L)
    (small : ∀ n : ℕ, 7 < n → n ≤ 10 →
      ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ adjSum l = 0)
    (bases : ∀ n : ℕ, 11 ≤ n → n ≤ 10 + L → Anchored n) :
    ∀ n : ℕ, 7 < n → ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ adjSum l = 0 := by
  have all_bases (n : ℕ) : 11 ≤ n → Anchored n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h : n ≤ 10 + L
      · exact bases n hn h
      · have prior := ih (n - L) (by omega) (by omega)
        have next := extend T (n := n - L) (by omega) prior
        simpa only [Nat.sub_add_cancel (show L ≤ n by omega)] using next
  intro n hn
  by_cases small_n : n ≤ 10
  · exact small n hn small_n
  · obtain ⟨m, p, z⟩ := all_bases n (by omega)
    exact ⟨_, p, z⟩

end MO316208Extension

#print axioms MO316208Extension.certificate_of_check
#print axioms MO316208Extension.assemble
