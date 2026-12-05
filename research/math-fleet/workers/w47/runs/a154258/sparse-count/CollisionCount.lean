module

public import OffDiagonal
public import Counting
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace A154258.Gap

/-- The sum associated to a triple of remainder, unsquared index, squared index. -/
def total (x : ℕ × ℕ × ℕ) : ℕ := x.1 + Nat.fib x.2.1 + Nat.fib x.2.2 ^ 2

private def keep (P : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  8*P+5 ≤ x.2.1 ∧ 8*P+5 ≤ x.2.2 ∧ (x.2.1 + 10 ≤ 2*x.2.2 ∨ 2*x.2.2 + 10 ≤ x.2.1)

/-- The excess of the number of input triples over the number of distinct
outputs is at most linear in the index cutoff, uniformly for arbitrary subsets. -/
theorem excess_linear (A : Finset (ℕ × ℕ × ℕ)) (P K : ℕ)
    (hA : ∀ x ∈ A, x.1 ≤ P ∧ x.2.1 < K ∧ x.2.2 < K) :
    A.card ≤ (A.image total).card + (P + 1) * K * (16 * P + 29) := by
  classical
  let B := 8 * P + 5
  let G := A.filter (keep P)
  let L := Finset.range (P+1) ×ˢ (Finset.range B ×ˢ Finset.range K)
  let R := Finset.range (P+1) ×ˢ (Finset.range K ×ˢ Finset.range B)
  let W := Finset.range (P+1) ×ˢ (Finset.range K ×ˢ Finset.range 19)
  let D := W.image (fun x => (x.1, 2 * x.2.1 + x.2.2 - 9, x.2.1))
  have hG : Set.InjOn total (↑G) := by
    rintro ⟨p,s,t⟩ hx ⟨q,u,v⟩ hy he
    obtain ⟨hxA,hs,ht,hst⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyA,hu,hv,huv⟩ := Finset.mem_filter.mp hy
    obtain ⟨rfl,rfl,rfl⟩ := off_diagonal_injective (hA _ hxA).1 (hA _ hyA).1
      hs ht hu hv hst huv he
    rfl
  have hgood : G.card ≤ (A.image total).card := by
    rw [← Finset.card_image_of_injOn hG]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hcover : A ⊆ G ∪ (L ∪ R ∪ D) := by
    rintro ⟨p,s,t⟩ ha
    obtain ⟨hp,hs,ht⟩ := hA _ ha
    by_cases hsl : s < B
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (by simpa [L] using And.intro (show p < P + 1 by omega) (And.intro hsl ht))))
    by_cases htl : t < B
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (by simpa [R] using And.intro (show p < P + 1 by omega) (And.intro hs htl))))
    by_cases hdiag : s + 10 ≤ 2*t ∨ 2*t + 10 ≤ s
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨ha,show keep P (p,s,t) from
        ⟨Nat.le_of_not_gt hsl, Nat.le_of_not_gt htl, hdiag⟩⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(p,t,s+9-2*t),?_,?_⟩
      · have hp' : p < P+1 := by omega
        have hi : s+9-2*t < 19 := by omega
        simpa [W] using And.intro hp' (And.intro ht hi)
      · change (p,2*t+(s+9-2*t)-9,t) = (p,s,t)
        rw [show 2*t+(s+9-2*t)-9 = s by omega]
  have hbad : (L ∪ R ∪ D).card ≤ (P + 1) * K * (16 * P + 29) := by
    have hD : D.card ≤ W.card := Finset.card_image_le
    calc
      _ ≤ (L ∪ R).card + D.card := Finset.card_union_le _ _
      _ ≤ (L.card + R.card) + W.card := Nat.add_le_add (Finset.card_union_le _ _) hD
      _ = _ := by simp [L,R,W,B]; ring
  calc
    _ ≤ (G ∪ (L ∪ R ∪ D)).card := Finset.card_le_card hcover
    _ ≤ G.card + (L ∪ R ∪ D).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hgood hbad

/-- For sums below 2^b and bounded remainders, passing from a finite set of
triples to distinct integers costs at most (P+1)(2b+2)(16P+29) triples. -/
theorem excess_at_dyadic_cutoff (A : Finset (ℕ × ℕ × ℕ)) (P b : ℕ)
    (hA : ∀ x ∈ A, x.1 ≤ P ∧ total x < 2 ^ b) :
    A.card ≤ (A.image total).card + (P + 1) * (2*b+2) * (16*P+29) := by
  apply excess_linear
  rintro ⟨p,s,t⟩ hx
  obtain ⟨hp,hn⟩ := hA _ hx
  change p + Nat.fib s + Nat.fib t ^ 2 < _ at hn
  have hs := Counting.index_lt_of_fib_lt (show Nat.fib s < 2^b by omega)
  have hpow := Nat.le_self_pow (by decide : 2 ≠ 0) (Nat.fib t)
  have ht := Counting.index_lt_of_fib_lt (show Nat.fib t < 2^b by omega)
  exact ⟨hp,hs,ht⟩

/-- Among the distinct outputs, at most linearly many can have two or more
different input triples. The fiber count is for the specified set A. -/
theorem multiple_outputs_at_dyadic_cutoff (A : Finset (ℕ × ℕ × ℕ)) (P b : ℕ)
    (hA : ∀ x ∈ A, x.1 ≤ P ∧ total x < 2 ^ b) :
    ((A.image total).filter (fun n => 1 < (A.filter (fun x => total x = n)).card)).card ≤
      (P + 1) * (2*b+2) * (16*P+29) := by
  classical
  let S := A.image total
  let c (n : ℕ) := (A.filter (fun x => total x = n)).card
  have hsum : S.card + (S.filter (fun n => 1 < c n)).card ≤ A.card := calc
    _ = (∑ _n ∈ S, (1 : ℕ)) + ∑ _n ∈ S.filter (fun n => 1 < c n), (1 : ℕ) := by simp
    _ = ∑ n ∈ S, (1 + if 1 < c n then 1 else 0) := by
      rw [Finset.sum_filter, Finset.sum_add_distrib]
    _ ≤ ∑ n ∈ S, c n := by
      refine Finset.sum_le_sum (fun n hn => ?_)
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
      have hpos : 0 < c (total x) := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      split <;> omega
    _ = A.card := (Finset.card_eq_sum_card_image total A).symm
  have h : A.card ≤ S.card + (P + 1) * (2*b+2) * (16*P+29) :=
    excess_at_dyadic_cutoff A P b hA
  change (S.filter (fun n => 1 < c n)).card ≤ _
  omega

end A154258.Gap

#print axioms A154258.Gap.excess_linear
#print axioms A154258.Gap.excess_at_dyadic_cutoff

#print axioms A154258.Gap.multiple_outputs_at_dyadic_cutoff
