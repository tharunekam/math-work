import DegreeTrim
import PackingCount
import C4PentagonDeletion

/-! An upper bound for the order of a four-cycle-free graph in terms of the
largest number of pairwise anticomplete pentagons it contains. -/

namespace Erdos159Research

open Finset SimpleGraph
open PentagonCorona

/-- Every pairwise anticomplete pentagon packing has at most b members.
No assumption on triangles or on degrees is needed for the resulting order bound. -/
theorem order_le_of_anticomplete_packing_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hpack : ∀ P : List (Copy (cycleGraph 5) G),
      P.Pairwise (fun f g => ∀ i, outsidePentagon G f (g i)) → P.length ≤ b) :
    Fintype.card V ≤ 400 * b ^ 2 +
      4 * (G.indepNum * (Nat.sqrt (2 * G.indepNum - 1) + 2)) := by
  classical
  let n := Fintype.card V
  let s := Nat.sqrt n
  let a := G.indepNum
  let F := a * (Nat.sqrt (2 * a - 1) + 2)
  let S := Finset.univ.filter (fun v : V => G.degree v ≤ 2 * s + 1)
  have half : n ≤ 2 * S.card := card_le_twice_low_degree_card G h4
  have size (f : Copy (cycleGraph 5) G) (located : ∀ i, f i ∈ S) :
      (pentagonRegion G S f).card ≤ 10 * s := by
    have degreeBound (i : Fin 5) : G.degree (f i) ≤ 2 * s + 1 :=
      (Finset.mem_filter.mp (located i)).2
    calc
      _ ≤ 5 * (2 * s + 1 - 1) :=
        pentagonRegion_card_le_five_degree G S (2 * s + 1) f degreeBound
      _ = 10 * s := by omega
  obtain ⟨P, R, pairwise, _, _, free, count⟩ :=
    exists_counted_anticomplete_packing G S (10 * s) size
  have remainder : R.card ≤ F :=
    no_pentagon_induce_finset_order_bound G R a h4 free
      (fun _ _ independent => independent.card_le_indepNum)
  have cover : S.card ≤ b * (10 * s) + F :=
    count.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (hpack P pairwise)) remainder)
  have full : n ≤ 2 * (b * (10 * s) + F) :=
    half.trans (Nat.mul_le_mul_left 2 cover)
  have hs : s ^ 2 ≤ n := by simpa only [pow_two] using Nat.sqrt_le n
  have hsInt : (s : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hs
  have youngInt : 40 * (b : ℤ) * (s : ℤ) ≤ (n : ℤ) + 400 * (b : ℤ) ^ 2 := by
    nlinarith only [hsInt, sq_nonneg ((s : ℤ) - 20 * (b : ℤ))]
  have young : 40 * b * s ≤ n + 400 * b ^ 2 := by exact_mod_cast youngInt
  change n ≤ 400 * b ^ 2 + 4 * F
  nlinarith only [full, young]

#print axioms Erdos159Research.order_le_of_anticomplete_packing_bound

end Erdos159Research
