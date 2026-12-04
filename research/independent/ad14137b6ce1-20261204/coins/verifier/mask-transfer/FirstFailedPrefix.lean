import ProtectedCoinMasks

namespace IndependentCoins489584.Corridor

open OMA.S_mo_489584 OMA.CoinMaximum489584

def digitMask : List ℕ → Multiset ℕ
  | [] => 0
  | e :: es => 2^e ::ₘ digitMask es

@[simp] theorem digitMask_card (es : List ℕ) : (digitMask es).card = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa [digitMask] using congrArg Nat.succ ih

@[simp] theorem digitMask_sum (es : List ℕ) :
    (digitMask es).sum = (es.map (fun e => 2^e)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [digitMask, ih]

@[simp] theorem digitMask_append (xs ys : List ℕ) :
    digitMask (xs ++ ys) = digitMask xs + digitMask ys := by
  induction xs with
  | nil => simp [digitMask]
  | cons e es ih => simp [digitMask, ih, Multiset.cons_add]

theorem mem_digitMask {a : ℕ} {es : List ℕ} :
    a ∈ digitMask es ↔ ∃ e ∈ es, a = 2^e := by
  induction es with
  | nil => simp [digitMask]
  | cons e es ih => simp [digitMask, ih, eq_comm, or_and_right, exists_or]

/-- Every finite nonoptimal extension of an optimal anchor has a first
    failed prefix. No power-chain or ray-exclusion hypothesis is used. -/
theorem first_nonshortest_prefix {S : Set ℕ} (es : List ℕ) (A : Multiset ℕ)
    (hA : IsShortest S A.sum A)
    (hfail : ¬ IsShortest S (A + digitMask es).sum (A + digitMask es)) :
    ∃ pre e post, es = pre ++ e :: post ∧
      IsShortest S (A + digitMask pre).sum (A + digitMask pre) ∧
      ¬ IsShortest S (2^e ::ₘ (A + digitMask pre)).sum
        (2^e ::ₘ (A + digitMask pre)) := by
  induction es generalizing A with
  | nil => simp [digitMask] at hfail; exact False.elim (hfail hA)
  | cons e es ih =>
    by_cases hnext : IsShortest S (2^e ::ₘ A).sum (2^e ::ₘ A)
    · have htail : ¬ IsShortest S ((2^e ::ₘ A) + digitMask es).sum
          ((2^e ::ₘ A) + digitMask es) := by
        simpa only [digitMask, Multiset.add_cons, Multiset.cons_add] using hfail
      obtain ⟨pre, f, post, hsplit, hgood, hbad⟩ := ih (2^e ::ₘ A) hnext htail
      refine ⟨e :: pre, f, post, ?_, ?_, ?_⟩
      · simp [hsplit]
      · simpa only [digitMask, Multiset.add_cons, Multiset.cons_add] using hgood
      · simpa only [digitMask, Multiset.add_cons, Multiset.cons_add] using hbad
    · exact ⟨[], e, es, rfl, by simpa [digitMask] using hA,
        by simpa [digitMask] using hnext⟩

/-- A represented multiset that is not shortest strictly exceeds the chosen
    optimal cardinality. This elementary step does not require uniqueness. -/
theorem nonshortest_card_lt {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) {M : Multiset ℕ}
    (hM : IsRep S M.sum M) (hbad : ¬ IsShortest S M.sum M) :
    (R M.sum).card < M.card := by
  by_contra! hge
  apply hbad
  refine ⟨hM, fun T hT => ?_⟩
  exact hge.trans ((hR M.sum).2 T hT)

/-- A prefix before the first failure, and its remaining suffix, inherit the
    strict exponent inequalities from the descending original list. -/
theorem descending_split_bounds {es pre post : List ℕ} {e : ℕ}
    (hsort : es.Pairwise (· > ·)) (hsplit : es = pre ++ e :: post) :
    (∀ f ∈ pre, e < f) ∧ (∀ f ∈ post, f < e) := by
  rw [hsplit] at hsort
  obtain ⟨_, htail, hcross⟩ := List.pairwise_append.mp hsort
  constructor
  · intro f hf
    exact hcross f hf e (by simp)
  · exact (List.pairwise_cons.mp htail).1

end IndependentCoins489584.Corridor

#print axioms IndependentCoins489584.Corridor.first_nonshortest_prefix
#print axioms IndependentCoins489584.Corridor.nonshortest_card_lt
#print axioms IndependentCoins489584.Corridor.descending_split_bounds
