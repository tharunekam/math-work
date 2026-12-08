module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.List.Nat.Prod
public import Init.Data.List.Sublist
public import Init.ByCases
public import Init.Omega
public import Init.WFTactics

@[expose] public section

/-! The tag-removal loop of witeg4's even-abundance search. A child keeps
the old tags whose product is the quotient after its selected donors have
been paid. The proof also identifies the kept tags as an actual sublist. -/
namespace WitegTagConsume

def step (state : Nat × List Nat) (q : Nat) : Nat × List Nat :=
  if state.1 % q == 0 then (state.1 / q, q :: state.2) else state

def consume (tags : List Nat) (left : Nat) : Nat × List Nat :=
  tags.foldl step (left, [])

private theorem decompose {tags : List Nat}
    (positive : ∀ q ∈ tags, 0 < q)
    (prime : ∀ q ∈ tags, ∀ d, d ∣ q → d = 1 ∨ d = q)
    {left : Nat} (divides : left ∣ tags.prod) (acc : List Nat) :
    ∃ kept : List Nat, kept.Sublist tags ∧ kept.prod = left ∧
      tags.foldl step (left, acc) = (1, kept.reverse ++ acc) := by
  induction tags generalizing left acc with
  | nil =>
    have one : left = 1 := Nat.eq_one_of_dvd_one divides
    subst left
    exact ⟨[], .slnil, rfl, rfl⟩
  | cons q qs ih =>
    have qp : 0 < q := positive q (by simp)
    have pos' : ∀ r ∈ qs, 0 < r := fun r hr => positive r (List.mem_cons_of_mem q hr)
    have pr' : ∀ r ∈ qs, ∀ d, d ∣ r → d = 1 ∨ d = r :=
      fun r hr => prime r (List.mem_cons_of_mem q hr)
    by_cases paid : q ∣ left
    · have mul : q * (left / q) = left := Nat.mul_div_cancel' paid
      have rest : left/q ∣ qs.prod := by
        apply (Nat.mul_dvd_mul_iff_left qp).mp
        rw [mul]
        exact divides
      obtain ⟨kept, sub, prod, result⟩ := ih pos' pr' rest (q :: acc)
      refine ⟨q :: kept, .cons_cons _ sub, by rw [List.prod_cons, prod, mul], ?_⟩
      simpa [List.foldl_cons, step, Nat.mod_eq_zero_of_dvd paid, List.append_assoc] using result
    · have cop : Nat.Coprime left q := by
        rcases prime q (by simp) _ (Nat.gcd_dvd_right left q) with h | h
        · exact h
        · exact False.elim (paid (h ▸ Nat.gcd_dvd_left left q))
      have rest : left ∣ qs.prod := cop.dvd_of_dvd_mul_left divides
      obtain ⟨kept, sub, prod, result⟩ := ih pos' pr' rest acc
      refine ⟨kept, .cons _ sub, prod, ?_⟩
      have nonzero : left % q ≠ 0 := fun h => paid (Nat.dvd_of_mod_eq_zero h)
      simpa [List.foldl_cons, step, nonzero] using result

/-- Every affordable selection leaves a valid child. The final divisibility
test has remainder one and the returned resource list has exactly the
unconsumed product, even if equal primes occurred as separate resources. -/
theorem consume_exact {tags : List Nat}
    (positive : ∀ q ∈ tags, 0 < q)
    (prime : ∀ q ∈ tags, ∀ d, d ∣ q → d = 1 ∨ d = q)
    {left : Nat} (divides : left ∣ tags.prod) :
    (consume tags left).1 = 1 ∧ (consume tags left).2.prod = left ∧
      (consume tags left).2.reverse.Sublist tags := by
  obtain ⟨kept, sub, prod, result⟩ := decompose positive prime divides []
  simp only [consume, result, List.append_nil, List.reverse_reverse, List.prod_reverse]
  exact ⟨True.intro, prod, sub⟩

end WitegTagConsume
