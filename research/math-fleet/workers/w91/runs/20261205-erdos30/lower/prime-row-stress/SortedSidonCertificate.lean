import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card

namespace W91.SortedSidonCertificate

/-- Check only adjacent entries, with one comparison per list node. -/
def above (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => decide (a < b) && above b bs

def increasing : List ℕ → Bool
  | [] => true
  | a :: as => above a as

private theorem above_pairwise (a : ℕ) (xs : List ℕ) (h : above a xs = true) :
    (a :: xs).Pairwise (· < ·) := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    change (decide (a < b) && above b bs) = true at h
    obtain ⟨hab, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hab' : a < b := of_decide_eq_true hab
    have hb := ih b hrest
    apply List.pairwise_cons.mpr
    refine ⟨?_, hb⟩
    intro c hc
    rcases List.mem_cons.mp hc with he | he
    · simpa [he] using hab'
    · exact hab'.trans ((List.pairwise_cons.mp hb).1 c he)

private theorem nodup_of_increasing {xs : List ℕ} (h : increasing xs = true) :
    xs.Nodup := by
  cases xs with
  | nil => simp
  | cons a as => exact (above_pairwise a as h).imp (fun hab => Nat.ne_of_lt hab)

/-- Each ordered pair of marks with left endpoint at most its right endpoint. -/
def orderedPairs (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.flatMap fun a => (xs.filter (fun b => decide (a ≤ b))).map fun b => (a,b)

private theorem ordered_mem {xs : List ℕ} {a b : ℕ}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≤ b) : (a,b) ∈ orderedPairs xs := by
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
  simp [hb, hab]

def pairSum (p : ℕ × ℕ) : ℕ := p.1 + p.2

/-- The computational step sorts |xs|(|xs|+1)/2 sums for a strictly increasing input. -/
def check (xs : List ℕ) : Bool :=
  increasing (((orderedPairs xs).map pairSum).mergeSort (fun a b => decide (a ≤ b)))

private theorem sidon_of_pair_nodup {xs : List ℕ} (hs' : ((orderedPairs xs).map pairSum).Nodup) :
    IsSidon (xs.toFinset : Set ℕ) := by
  rw [Set.isSidon_iff_le]
  intro a ha b hb c hc d hd hab hcd he
  have hp : (a,b) ∈ orderedPairs xs := ordered_mem (by simpa using ha) (by simpa using hb) hab
  have hq : (c,d) ∈ orderedPairs xs := ordered_mem (by simpa using hc) (by simpa using hd) hcd
  have heq : (a,b) = (c,d) := List.inj_on_of_nodup_map hs' hp hq he
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem sidon_of_check {xs : List ℕ} (h : check xs = true) :
    IsSidon (xs.toFinset : Set ℕ) := by
  have hs : (((orderedPairs xs).map pairSum).mergeSort (fun a b => decide (a ≤ b))).Nodup :=
    nodup_of_increasing h
  exact sidon_of_pair_nodup (List.nodup_mergeSort.mp hs)

/-- A set bit records a previously seen unordered pair sum. All recursive calls
consume one list cell, and the kernel directly reduces the Nat bit operations. -/
def fresh (seen : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest =>
    if seen.testBit a then false else fresh (seen ||| (1 <<< a)) rest

private theorem fresh_spec (xs : List ℕ) (seen : ℕ) (h : fresh seen xs = true) :
    xs.Nodup ∧ ∀ n ∈ xs, seen.testBit n = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons a rest ih =>
    cases ha : seen.testBit a with
    | true => simp [fresh, ha] at h
    | false =>
      have tail : fresh (seen ||| (1 <<< a)) rest = true := by simpa [fresh, ha] using h
      obtain ⟨hn, off⟩ := ih _ tail
      have bits {j : ℕ} (hj : j ∈ rest) :
          seen.testBit j = false ∧ (1 <<< a : ℕ).testBit j = false := by
        apply Bool.or_eq_false_iff.mp
        simpa only [Nat.testBit_or] using off j hj
      refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
      · intro hm
        have positive : (1 <<< a : ℕ).testBit a = true := by
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
        have impossible : true = false := positive.symm.trans (bits hm).2
        cases impossible
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ha
        · exact (bits hj).1

def bitmapCheck (xs : List ℕ) : Bool := fresh 0 ((orderedPairs xs).map pairSum)

theorem sidon_of_bitmap {xs : List ℕ} (h : bitmapCheck xs = true) :
    IsSidon (xs.toFinset : Set ℕ) :=
  sidon_of_pair_nodup (fresh_spec _ 0 h).1

private theorem interval_of_sidon (xs : List ℕ) (N : ℕ)
    (hi : increasing xs = true)
    (hb : xs.all (fun a => decide (1 ≤ a ∧ a ≤ N)) = true)
    (hs : IsSidon (xs.toFinset : Set ℕ)) :
    xs.length ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  have sub : xs.toFinset ⊆ Finset.Icc 1 N := by
    intro a ha
    apply Finset.mem_Icc.mpr
    exact of_decide_eq_true ((List.all_eq_true.mp hb) a (by simpa using ha))
  rw [← List.toFinset_card_of_nodup (nodup_of_increasing hi)]
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, hs⟩)

theorem interval_of_checks (xs : List ℕ) (N : ℕ)
    (hi : increasing xs = true)
    (hb : xs.all (fun a => decide (1 ≤ a ∧ a ≤ N)) = true)
    (hs : check xs = true) :
    xs.length ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard :=
  interval_of_sidon xs N hi hb (sidon_of_check hs)

theorem interval_of_bitmap (xs : List ℕ) (N : ℕ)
    (hi : increasing xs = true)
    (hb : xs.all (fun a => decide (1 ≤ a ∧ a ≤ N)) = true)
    (hs : bitmapCheck xs = true) :
    xs.length ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard :=
  interval_of_sidon xs N hi hb (sidon_of_bitmap hs)

end W91.SortedSidonCertificate
