import H11TwoCut

namespace H11TwoCut

open H11Obstruction (mark Row)
open TwoCutCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def increasing : ℕ → ℕ → Bool
  | _, 0 => true
  | i, n+1 => decide (mark i < mark (i+1)) && increasing (i+1) n

private theorem increasing_ok : increasing 0 2048 = true := by decide

private theorem increasing_spec (n i k : ℕ) (h : increasing i n = true) (hk : k < n) :
    mark (i+k) < mark (i+k+1) := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    have h0 : mark i < mark (i+1) := by
      by_contra hno
      simp [increasing, hno] at h
    have ht : increasing (i+1) n = true := by simpa [increasing, h0] using h
    cases k with
    | zero => simpa using h0
    | succ k =>
      have hh := ih (i+1) k ht (by omega)
      have he : i+1+k = i+(k+1) := by omega
      rw [he] at hh
      exact hh

private theorem original_step (k : ℕ) (hk : k+1 < 2049) : base k < base (k+1) := by
  have h := increasing_spec 2048 0 k increasing_ok (by omega)
  simp only [Nat.zero_add] at h
  change (mark k : ℤ) < (mark (k+1) : ℤ)
  exact_mod_cast h

private theorem translate_step (x : ℕ → ℤ) (q k : ℕ) (b : ℤ)
    (hi : x k < x (k+1)) (hg : b < x q - x (q-1)) :
    SecondCutTransport.translate x q b k < SecondCutTransport.translate x q b (k+1) := by
  by_cases he : k+1 = q
  · have hp : q-1 = k := by omega
    rw [hp, ← he] at hg
    unfold SecondCutTransport.translate
    split_ifs <;> omega
  · unfold SecondCutTransport.translate
    split_ifs <;> omega

private theorem gap_int (t s : ℕ) (h : s < mark t - mark (t-1)) :
    (s : ℤ) < base t - base (t-1) := by
  unfold base
  omega

theorem double_step (t s q b k : ℕ) (htq : t < q) (hk : k+1 < 2049)
    (gs : s < mark t - mark (t-1)) (gb : b < mark q - mark (q-1)) :
    finalMarks t s q b k < finalMarks t s q b (k+1) := by
  have hfirst := translate_step base t k s (original_step k hk) (gap_int t s gs)
  have hsecond : (b : ℤ) < first t s q - first t s (q-1) := by
    have hq : first t s q = base q - (s : ℤ) := by
      simp [first, SecondCutTransport.translate, show t ≤ q by omega]
    have hp : first t s (q-1) = base (q-1) - (s : ℤ) := by
      simp [first, SecondCutTransport.translate, show t ≤ q-1 by omega]
    rw [hq, hp]
    have h := gap_int q b gb
    omega
  exact translate_step (first t s) q k b hfirst hsecond

private theorem lt_between (y : ℕ → ℤ) (h : ∀ k, k+1 < 2049 → y k < y (k+1))
    {i j : ℕ} (hij : i < j) (hj : j < 2049) : y i < y j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hs := h k hj
    by_cases he : i = k
    · simpa [he] using hs
    · exact (ih (by omega) (by omega)).trans hs

/-- Different unordered *values*, including possible double summands, collide
after every admissible two-gap shortening lowering index eight. -/
theorem two_shift_sum_collision (t s q b : ℕ) (ht : 1 ≤ t)
    (htq : t < q) (hq : q < 2049) (hs : 0 < s) (hb : 0 < b)
    (gs : s < mark t - mark (t-1)) (gb : b < mark q - mark (q-1))
    (hbetter : finalMarks t s q b 8 < base 8) :
    ∃ w : Row, Good (finalMarks t s q b) w ∧
      ¬ ((finalMarks t s q b w.j = finalMarks t s q b w.v ∧
          finalMarks t s q b w.u = finalMarks t s q b w.i) ∨
         (finalMarks t s q b w.j = finalMarks t s q b w.i ∧
          finalMarks t s q b w.u = finalMarks t s q b w.v)) := by
  have h8 : t ≤ 8 := by
    by_contra! hn
    have ht' : ¬ t ≤ 8 := by omega
    have hq' : ¬ q ≤ 8 := by omega
    simp [finalMarks, first, SecondCutTransport.translate, ht', hq'] at hbetter
  obtain ⟨w, hg⟩ := all_two_shifts_obstructed t s q b ht h8 htq hq hs hb gs gb
  obtain ⟨hij,hj,huv,hv,hne⟩ := hg.1
  have hi := hij.trans hj
  have hu := huv.trans hv
  have hinj {a c : ℕ} (ha : a < 2049) (hc : c < 2049)
      (he : finalMarks t s q b a = finalMarks t s q b c) : a = c := by
    have hh := double_step t s q b
    rcases lt_trichotomy a c with hlt | hsame | hgt
    · have h := lt_between _ (fun k hk => hh k htq hk gs gb) hlt hc
      omega
    · exact hsame
    · have h := lt_between _ (fun k hk => hh k htq hk gs gb) hgt ha
      omega
  refine ⟨w, hg, ?_⟩
  rintro (h | h)
  · exact hne (Or.inl ⟨hinj hj hv h.1, hinj hu hi h.2⟩)
  · exact hne (Or.inr ⟨hinj hj hi h.1, hinj hu hv h.2⟩)

end H11TwoCut
