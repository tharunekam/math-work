import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.List.Nodup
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

theorem sidon_of_check {xs : List ℕ} (h : check xs = true) :
    IsSidon (xs.toFinset : Set ℕ) := by
  have hs : (((orderedPairs xs).map pairSum).mergeSort (fun a b => decide (a ≤ b))).Nodup :=
    nodup_of_increasing h
  have hs' : ((orderedPairs xs).map pairSum).Nodup := List.nodup_mergeSort.mp hs
  rw [Set.isSidon_iff_le]
  intro a ha b hb c hc d hd hab hcd he
  have hp : (a,b) ∈ orderedPairs xs := ordered_mem (by simpa using ha) (by simpa using hb) hab
  have hq : (c,d) ∈ orderedPairs xs := ordered_mem (by simpa using hc) (by simpa using hd) hcd
  have heq : (a,b) = (c,d) := List.inj_on_of_nodup_map hs' hp hq he
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem interval_of_checks (xs : List ℕ) (N : ℕ)
    (hi : increasing xs = true)
    (hb : xs.all (fun a => decide (1 ≤ a ∧ a ≤ N)) = true)
    (hs : check xs = true) :
    xs.length ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  have sub : xs.toFinset ⊆ Finset.Icc 1 N := by
    intro a ha
    apply Finset.mem_Icc.mpr
    exact of_decide_eq_true ((List.all_eq_true.mp hb) a (by simpa using ha))
  rw [← List.toFinset_card_of_nodup (nodup_of_increasing hi)]
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, sidon_of_check hs⟩)

end W91.SortedSidonCertificate
