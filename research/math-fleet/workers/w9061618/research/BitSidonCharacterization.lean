prelude
import BitSidonCompleteness

namespace DenseSidon.FiniteCertificate

open DenseSidon.Greedy

private theorem pairSums_witness {xs : List Nat} {t : Nat} (ht : t ∈ pairSums xs) :
    ∃ a ∈ xs, ∃ b ∈ xs, a + b = t := by
  induction xs with
  | nil => cases ht
  | cons x xs ih =>
    have both : t ∈ ((x :: xs).map (fun y => x+y)) ++ pairSums xs := ht
    cases List.mem_append.mp both with
    | inl row =>
      obtain ⟨y, hy, e⟩ := List.mem_map.mp row
      exact ⟨x, List.mem_cons_self, y, hy, e⟩
    | inr old =>
      obtain ⟨a, ha, b, hb, e⟩ := ih old
      exact ⟨a, List.mem_cons_of_mem x ha, b, List.mem_cons_of_mem x hb, e⟩

/-- Distinct elements of a Sidon set have distinct unordered pair sums in any
enumeration. The list of sums includes the diagonal pairs. -/
theorem pairSums_nodup_of_sidon {xs : List Nat} (hn : xs.Nodup)
    (hs : Sidon (fun y => y ∈ xs)) : (pairSums xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hn
    have oldSidon : Sidon (fun y => y ∈ xs) := by
      intro a b c d ha hb hc hd e
      exact hs a b c d (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb)
        (List.mem_cons_of_mem x hc) (List.mem_cons_of_mem x hd) e
    change (((x :: xs).map (fun y => x+y)) ++ pairSums xs).Nodup
    refine List.nodup_append.mpr ⟨?_, ih tail oldSidon, ?_⟩
    · exact List.Pairwise.map (fun y => x+y) (fun _ _ ne e => ne (Nat.add_left_cancel e)) hn
    · intro s hsRow t ht e
      obtain ⟨y, hy, ey⟩ := List.mem_map.mp hsRow
      obtain ⟨a, ha, b, hb, eab⟩ := pairSums_witness ht
      have collision := hs x y a b List.mem_cons_self hy
        (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb) (ey.trans (e.trans eab.symm))
      cases collision with
      | inl direct => exact fresh (direct.1.symm ▸ ha)
      | inr swapped => exact fresh (swapped.1.symm ▸ hb)

private theorem scan_nodup_of_valid (xs : List Nat) (h : (scan xs).valid = true) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    change ((scan xs).valid && (!((scan xs).points.testBit x) &&
      decide ((((scan (x :: xs)).points <<< x) &&& (scan xs).sums) = 0))) = true at h
    obtain ⟨previous, tests⟩ := Bool.and_eq_true_iff.mp h
    refine List.nodup_cons.mpr ⟨?_, ih previous⟩
    intro hit
    have present := (scan_point_bit_iff xs x).mpr hit
    have absent := (Bool.and_eq_true_iff.mp tests).1
    simp [present] at absent

/-- The scanner recognizes exactly duplicate-free enumerations of finite Sidon sets. -/
theorem scan_valid_iff_nodup_sidon (xs : List Nat) :
    (scan xs).valid = true ↔ xs.Nodup ∧ Sidon (fun y => y ∈ xs) := by
  constructor
  · intro good
    exact ⟨scan_nodup_of_valid xs good, sidon_of_bit_scan xs good⟩
  · intro both
    obtain ⟨distinct, sidon⟩ := both
    exact scan_valid_of_pairSums_nodup xs (pairSums_nodup_of_sidon distinct sidon)

end DenseSidon.FiniteCertificate

#print axioms DenseSidon.FiniteCertificate.pairSums_nodup_of_sidon
#print axioms DenseSidon.FiniteCertificate.scan_valid_iff_nodup_sidon
