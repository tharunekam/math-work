import QuantitativeLower
import OddCofaceCount

/-!
# Completing a complex with few top simplices that have three missing ridges

The count is taken over all candidate top simplices on the same vertex set.
Only candidates with at least three missing boundary ridges count against the
bound. The theorem applies in every dimension at least two.
-/

namespace W112.Quantitative

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.LocalCompletion

variable {m n : ℕ}

private theorem absent_antitone {X Y : Family m} (hXY : X ⊆ Y) (T : Face m) :
    absent Y n T ⊆ absent X n T := by
  intro s hs
  obtain ⟨hc, hm, hst⟩ := mem_absent.mp hs
  exact mem_absent.mpr ⟨hc, fun hx => hm (hXY hx), hst⟩

private theorem bad_antitone {X Y : Family m} (hXY : X ⊆ Y) :
    badCofaces Y n ⊆ badCofaces X n := by
  intro T hT
  obtain ⟨_, hsize, hbad⟩ := Finset.mem_filter.mp hT
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsize,
    hbad.trans (Finset.card_le_card (absent_antitone hXY T))⟩

private theorem maximal_no_single {Y : Family m} (hn : 2 ≤ n)
    (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (T : Face m) (hT : T.card = n + 1) : (absent Y n T).card ≠ 1 := by
  classical
  intro hone
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
  have hsm : s ∈ absent Y n T := hs ▸ Finset.mem_singleton_self s
  obtain ⟨sc, smiss, st⟩ := mem_absent.mp hsm
  have room : 0 < (T \ s).card := by rw [Finset.card_sdiff_of_subset st, hT, sc]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp room
  obtain ⟨wT, ws⟩ := Finset.mem_sdiff.mp hw
  have other (t : Face m) (sub : t ⊆ insert w s) (tc : t.card = n) (ne : t ≠ s) : t ∈ Y := by
    by_contra htm
    have ht : t ∈ absent Y n T := mem_absent.mpr ⟨tc, htm, sub.trans (Finset.insert_subset wT st)⟩
    exact ne (Finset.mem_singleton.mp (hs ▸ ht))
  obtain ⟨bigger, cz, dz, az, _, _⟩ := expand_missing_ridge hY hd ha hn sc smiss ws other
  exact maximal _ bigger cz dz az

/-- The integral acyclic extension exists when fewer than `m-n` candidate
top simplices each have three or more missing ridges. -/
theorem extend_of_few_bad_cofaces {X : Family m} (hn : 2 ≤ n)
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (bound : (badCofaces X n).card < m - n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card = n → s ∈ Y := by
  classical
  let S := Finset.univ.filter (fun Y : Family m => X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hX, hd, ha⟩
  obtain ⟨Y, hy, hmax⟩ := Finset.exists_max_image S Finset.card ⟨X, start⟩
  obtain ⟨hXY, hY, hyd, hya⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (hs : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hXY.trans (Finset.ssubset_iff_subset_ne.mp hs).1, cz, dz, az⟩
    exact (not_le_of_gt (Finset.card_lt_card hs)) (hmax Z hz)
  have few : (badCofaces Y n).card < m - n :=
    lt_of_le_of_lt (Finset.card_le_card (bad_antitone hXY)) bound
  have lower := lower_complete_of_few_bad hn hY hyd hya few maximal
  let M := Finset.univ.filter (fun s : Face m => s.card = n ∧ s ∉ Y)
  have grade : ∀ s ∈ M, s.card = n := fun _ hs => (Finset.mem_filter.mp hs).2.1
  have incl : W112.oddCofaces n M ⊆ badCofaces Y n := by
    intro T ht
    obtain ⟨_, hT, hodd⟩ := Finset.mem_filter.mp ht
    change (absent Y n T).card % 2 = 1 at hodd
    have hne := maximal_no_single hn hY hyd hya maximal T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, by omega⟩
  refine ⟨Y, hXY, hY, hyd, hya, ?_⟩
  intro e he
  by_contra hmiss
  obtain ⟨T, hT, hodd⟩ := exists_odd_missing_coface hn hya lower he hmiss
  change Odd (absent Y n T).card at hodd
  obtain ⟨k, hk⟩ := hodd
  have parity : (absent Y n T).card % 2 = 1 := by omega
  have ht : T ∈ W112.oddCofaces n M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, parity⟩
  have boundOdd := W112.oddCofaceCount M grade ⟨T, ht⟩
  exact (not_lt_of_ge (boundOdd.trans (Finset.card_le_card incl))) few

end W112.Quantitative
