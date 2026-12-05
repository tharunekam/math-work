import FiniteSidonSources

namespace W91.FiniteSidonFamily

open W91.RowSidonCertificate

def sizeBound (m : ℕ) : Prop :=
  m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard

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
theorem size_of_crop (ys : List ℕ) (m start offset : ℕ)
    (hs : IsSidon (ys.toFinset : Set ℕ))
    (hl : (crop ys start m offset).length = m)
    (hc : ascending 1 ((m-1)^2-5) (crop ys start m offset) = true) : sizeBound m := by
  let window := (ys.drop start).take m
  let xs := window.map (· - offset)
  let N := (m-1)^2-5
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

end W91.FiniteSidonFamily
