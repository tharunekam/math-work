import Check
import Numbers
import PrimePrefix

namespace A257926Finite.Legendre

theorem next_of_counts {d p r : ℕ}
    (hd0 : Nat.count Nat.Prime d = r) (hd1 : Nat.count Nat.Prime (d+1) = r+1)
    (hp0 : Nat.count Nat.Prime p = r+1) (hp1 : Nat.count Nat.Prime (p+1) = r+2) :
    Next d p := by
  have hlt : d < p := by
    by_contra! hbad
    have hm := Nat.count_monotone Nat.Prime hbad
    omega
  have hp : p.Prime := Nat.count_succ_eq_succ_count_iff.mp (by omega)
  refine ⟨hlt, hp, ?_⟩
  intro q hq hdq
  by_contra! hqp
  have h₁ := Nat.count_monotone Nat.Prime (show d+1 ≤ q by omega)
  have h₂ := Nat.count_monotone Nat.Prime (show q+1 ≤ p by omega)
  have h₃ : Nat.count Nat.Prime (q+1) = Nat.count Nat.Prime q + 1 :=
    Nat.count_succ_eq_succ_count_iff.mpr hq
  omega

abbrev RankAt (a : ℕ) :=
  cutoff a < 200000 ∧ primePrefix (cutoff a) = a+4 ∧ primePrefix (cutoff a+1) = a+5

private def rankOK (a : ℕ) : Bool := decide (RankAt a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_0_96 : allOK rankOK 96 0 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_96_96 : allOK rankOK 96 96 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_192_96 : allOK rankOK 96 192 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_288_96 : allOK rankOK 96 288 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_384_96 : allOK rankOK 96 384 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_480_96 : allOK rankOK 96 480 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_576_96 : allOK rankOK 96 576 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_672_96 : allOK rankOK 96 672 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_768_96 : allOK rankOK 96 768 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_864_96 : allOK rankOK 96 864 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_960_96 : allOK rankOK 96 960 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1056_96 : allOK rankOK 96 1056 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1152_96 : allOK rankOK 96 1152 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1248_96 : allOK rankOK 96 1248 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1344_96 : allOK rankOK 96 1344 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1440_96 : allOK rankOK 96 1440 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1536_96 : allOK rankOK 96 1536 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1632_96 : allOK rankOK 96 1632 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1728_96 : allOK rankOK 96 1728 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rankOK_1824_44 : allOK rankOK 44 1824 = true := by decide +kernel

private theorem rankOK_0_192 : allOK rankOK 192 0 = true :=
  joinOK 96 96 0 rankOK_0_96 rankOK_96_96

private theorem rankOK_288_192 : allOK rankOK 192 288 = true :=
  joinOK 96 96 288 rankOK_288_96 rankOK_384_96

private theorem rankOK_192_288 : allOK rankOK 288 192 = true :=
  joinOK 96 192 192 rankOK_192_96 rankOK_288_192

private theorem rankOK_0_480 : allOK rankOK 480 0 = true :=
  joinOK 192 288 0 rankOK_0_192 rankOK_192_288

private theorem rankOK_480_192 : allOK rankOK 192 480 = true :=
  joinOK 96 96 480 rankOK_480_96 rankOK_576_96

private theorem rankOK_768_192 : allOK rankOK 192 768 = true :=
  joinOK 96 96 768 rankOK_768_96 rankOK_864_96

private theorem rankOK_672_288 : allOK rankOK 288 672 = true :=
  joinOK 96 192 672 rankOK_672_96 rankOK_768_192

private theorem rankOK_480_480 : allOK rankOK 480 480 = true :=
  joinOK 192 288 480 rankOK_480_192 rankOK_672_288

private theorem rankOK_0_960 : allOK rankOK 960 0 = true :=
  joinOK 480 480 0 rankOK_0_480 rankOK_480_480

private theorem rankOK_960_192 : allOK rankOK 192 960 = true :=
  joinOK 96 96 960 rankOK_960_96 rankOK_1056_96

private theorem rankOK_1248_192 : allOK rankOK 192 1248 = true :=
  joinOK 96 96 1248 rankOK_1248_96 rankOK_1344_96

private theorem rankOK_1152_288 : allOK rankOK 288 1152 = true :=
  joinOK 96 192 1152 rankOK_1152_96 rankOK_1248_192

private theorem rankOK_960_480 : allOK rankOK 480 960 = true :=
  joinOK 192 288 960 rankOK_960_192 rankOK_1152_288

private theorem rankOK_1440_192 : allOK rankOK 192 1440 = true :=
  joinOK 96 96 1440 rankOK_1440_96 rankOK_1536_96

private theorem rankOK_1728_140 : allOK rankOK 140 1728 = true :=
  joinOK 96 44 1728 rankOK_1728_96 rankOK_1824_44

private theorem rankOK_1632_236 : allOK rankOK 236 1632 = true :=
  joinOK 96 140 1632 rankOK_1632_96 rankOK_1728_140

private theorem rankOK_1440_428 : allOK rankOK 428 1440 = true :=
  joinOK 192 236 1440 rankOK_1440_192 rankOK_1632_236

private theorem rankOK_960_908 : allOK rankOK 908 960 = true :=
  joinOK 480 428 960 rankOK_960_480 rankOK_1440_428

private theorem rankOK_0_1868 : allOK rankOK 1868 0 = true :=
  joinOK 960 908 0 rankOK_0_960 rankOK_960_908

private theorem counts (a : ℕ) (ha : a < 1868) :
    Nat.count Nat.Prime (cutoff a) = a+4 ∧ Nat.count Nat.Prime (cutoff a+1) = a+5 := by
  have hc : RankAt a := of_decide_eq_true (getOK 1868 0 a (Nat.zero_le _) (by omega) rankOK_0_1868)
  obtain ⟨hb, hl, hr⟩ := hc
  exact ⟨(primePrefix_correct (n:=cutoff a) (by omega)).trans hl,
    (primePrefix_correct (n:=cutoff a+1) (by omega)).trans hr⟩

theorem cutoff_rank (a : ℕ) (ha : a < 1868) : (cutoff a).primeCounting = a+5 :=
  (counts a ha).2

theorem cutoff_next (a : ℕ) (ha : a < 1867) : Next (cutoff a) (cutoff (a+1)) := by
  obtain ⟨hl₀, hl₁⟩ := counts a (by omega)
  obtain ⟨hr₀, hr₁⟩ := counts (a+1) (by omega)
  exact next_of_counts hl₀ hl₁ (by omega) (by omega)

end A257926Finite.Legendre
