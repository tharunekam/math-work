import RowSidonCertificate
import Mathlib.Data.Nat.Sqrt

/-! Integer Sidon crop bounds with an arbitrary endpoint. The crop,
translation and ordering proofs are adapted from W91.SidonCropBounds at
efc9ee8a0ed9a62b872e402a3a81a144dfc70920. The certificate list
below checks a consecutive interval of orders with one proof per block. -/

namespace W866.SidonCrops

open W91.RowSidonCertificate

noncomputable abbrev capacity (N : ℕ) := (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard

def crop (source : List ℕ) (start count offset : ℕ) : List ℕ :=
  ((source.drop start).take count).map (· - offset)

/-- Check the interval and strict ordering in one left-to-right traversal. -/
def ascending (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | a :: xs => decide (lo ≤ a ∧ a ≤ hi) && ascending (a+1) hi xs

private theorem ascending_sound (xs : List ℕ) :
    ∀ lo hi, ascending lo hi xs = true →
      xs.Nodup ∧ ∀ a ∈ xs, lo ≤ a ∧ a ≤ hi := by
  induction xs with
  | nil => simp [ascending]
  | cons a xs ih =>
    intro lo hi h
    change (decide (lo ≤ a ∧ a ≤ hi) && ascending (a+1) hi xs) = true at h
    obtain ⟨ha', ht⟩ := Bool.and_eq_true_iff.mp h
    have ha : lo ≤ a ∧ a ≤ hi := of_decide_eq_true ha'
    obtain ⟨hn, hm⟩ := ih (a+1) hi ht
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨?_, hn⟩
      intro hx
      have hle := (hm a hx).1
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with hba | hb
      · simpa only [hba] using ha
      · obtain ⟨hb1, hb2⟩ := hm b hb
        exact ⟨by omega, hb2⟩

private theorem translate_back (offset : ℕ) (xs : List ℕ) :
    (∀ a ∈ xs, offset ≤ a) → (xs.map (· - offset)).map (· + offset) = xs := by
  induction xs with
  | nil => intro _; rfl
  | cons a xs ih =>
    intro hall
    have ha := hall a (by simp)
    have ht : ∀ b ∈ xs, offset ≤ b := fun b hb => hall b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, Nat.sub_add_cancel ha, ih ht]

/-- The source is checked once. A crop requires just its length and adjacent interval checks. -/
theorem size_of_crop (ys : List ℕ) (m start offset limit : ℕ)
    (hs : IsSidon (ys.toFinset : Set ℕ))
    (hl : (crop ys start m offset).length = m)
    (hc : ascending 1 limit (crop ys start m offset) = true) : m ≤ capacity limit := by
  let window := (ys.drop start).take m
  let xs := window.map (· - offset)
  let N := limit
  have hcheck : ascending 1 N xs = true := hc
  obtain ⟨hn, hm⟩ := ascending_sound xs 1 N hcheck
  have translated : xs.map (· + offset) = window := by
    apply translate_back
    intro a ha
    have hmem : a - offset ∈ xs := List.mem_map.mpr ⟨a, ha, rfl⟩
    have hpos := (hm _ hmem).1
    omega
  have hsub : (xs.map (· + offset)).Sublist ys := by
    rw [translated]
    exact (List.take_sublist m (ys.drop start)).trans (List.drop_sublist start ys)
  have hb : xs.all (fun a => decide (1 ≤ a ∧ a ≤ N)) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    exact decide_eq_true (hm a ha)
  change m ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard
  calc
    m = xs.length := hl.symm
    _ ≤ _ := interval_of_sidon xs N hn hb (sidon_of_translated_sublist offset hs hsub)

structure Ruler where
  marks : List ℕ
  sidon : IsSidon (marks.toFinset : Set ℕ)

structure Cut where
  ruler : Ruler
  start : ℕ
  offset : ℕ

def fits (pad m : ℕ) (c : Cut) : Bool :=
  let xs := crop c.ruler.marks c.start m c.offset
  decide (xs.length = m) && ascending 1 ((m-1)^2-pad) xs

def checks (pad : ℕ) : ℕ → List Cut → Bool
  | _, [] => true
  | m, c :: cs => fits pad m c && checks pad (m+1) cs

theorem checks_sound (pad : ℕ) (cs : List Cut) (lo : ℕ) (h : checks pad lo cs = true) :
    ∀ m : ℕ, lo ≤ m → m < lo+cs.length → m ≤ capacity ((m-1)^2-pad) := by
  induction cs generalizing lo with
  | nil =>
    intro m hl hh
    simp only [List.length_nil, Nat.add_zero] at hh
    omega
  | cons c cs ih =>
    intro m hl hh
    simp only [List.length_cons] at hh
    obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : m = lo
    · subst m
      obtain ⟨len, ordered⟩ := Bool.and_eq_true_iff.mp ok
      exact size_of_crop _ _ _ _ _ c.ruler.sidon (of_decide_eq_true len) ordered
    · exact ih (lo+1) tail m (by omega) (by omega)

theorem capacity_mono {a b : ℕ} (hab : a ≤ b) : capacity a ≤ capacity b := by
  unfold capacity Finset.maxSidonSubsetCard
  apply Finset.sup_mono
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1.trans (Finset.Icc_subset_Icc_right hab), hS.2⟩

/-- Convert a range of integer rulers to a pointwise lower bound on every
interval length in the matching square-root range. -/
theorem interval_of_sizes {lo hi pad N : ℕ}
    (bounds : ∀ m, lo+1 ≤ m → m ≤ hi → m ≤ capacity ((m-1)^2-pad))
    (low : lo^2 ≤ N+pad) (high : N+pad < hi^2) :
    (N+pad).sqrt+1 ≤ capacity N := by
  have a : lo ≤ (N+pad).sqrt := Nat.le_sqrt'.2 low
  have b : (N+pad).sqrt < hi := Nat.sqrt_lt'.2 high
  have fitsN : (((N+pad).sqrt+1-1)^2-pad) ≤ N := by
    rw [Nat.add_sub_cancel]
    have hs := Nat.sqrt_le' (N+pad)
    omega
  exact (bounds _ (by omega) (by omega)).trans (capacity_mono fitsN)

end W866.SidonCrops
