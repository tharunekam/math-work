import W872TerminalUpper

/-! # Signed exchanges for distance to a quarter-integer center -/

namespace W872CenteredExchange

open W34B3 W872TerminalUpper

/-- Four times the distance from x to (2N+1)/4. This point lies one
quarter below the midpoint of [1,N]. -/
def centeredWeight (N x : ℕ) : ℕ :=
  (4*x - (2*N+1)) + ((2*N+1) - 4*x)

theorem left_cheaper_iff {N u v : ℕ} (huv : u < v) :
    centeredWeight N u < centeredWeight N v ↔ N < u + v := by
  unfold centeredWeight
  omega

theorem right_cheaper_iff {N u v : ℕ} (huv : u < v) :
    centeredWeight N v < centeredWeight N u ↔ u + v ≤ N := by
  unfold centeredWeight
  omega

theorem centeredWeight_injective (N : ℕ) : Function.Injective (centeredWeight N) := by
  intro u v he
  unfold centeredWeight at he
  omega

/-- The two positive labels may repeat. The negative label must differ
from both. The displaced label may be any element whose cost is larger. -/
theorem signed_site_exchange {N : ℕ} {A : Finset ℕ} (hB : IsBh A 3)
    (ht : Terminal (centeredWeight N) N A) {p q r d w : ℕ}
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hd : d ∈ A)
    (hrp : r ≠ p) (hrq : r ≠ q) (hval : w + r = p + q)
    (hw : w ∈ Finset.Icc 1 N) (hcost : centeredWeight N w < centeredWeight N d) :
    w ∉ A ∧ ¬ IsBh (insert w (A.erase d)) 3 := by
  have hout : w ∉ A := by
    intro hi
    exact W34Signed.signedTriple_ne_mem hB hp hq hr hi hrp hrq (by omega)
  exact ⟨hout, ht d hd w hw hcost hout⟩

/-- For a<b<c the interior reflection a+c-b gives a cheaper exchange
for at least one of the two extreme labels. -/
theorem inner_exchange {N : ℕ} {A : Finset ℕ} (hs : A ⊆ Finset.Icc 1 N)
    (hB : IsBh A 3) (ht : Terminal (centeredWeight N) N A)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a < b) (hbc : b < c) :
    (centeredWeight N (a+c-b) < centeredWeight N a ∧
      ¬ IsBh (insert (a+c-b) (A.erase a)) 3) ∨
    (centeredWeight N (a+c-b) < centeredWeight N c ∧
      ¬ IsBh (insert (a+c-b) (A.erase c)) 3) := by
  let w := a+c-b
  have haw : a < w := by dsimp [w]; omega
  have hwc : w < c := by dsimp [w]; omega
  have he : w + b = a + c := by dsimp [w]; omega
  have hw : w ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
    ⟨le_trans (Finset.mem_Icc.mp (hs ha)).1 haw.le,
     le_trans hwc.le (Finset.mem_Icc.mp (hs hc)).2⟩
  by_cases hleft : a + w ≤ N
  · have hcost := (right_cheaper_iff haw).mpr hleft
    exact Or.inl ⟨hcost, (signed_site_exchange hB ht ha hc hb ha
      (Nat.ne_of_gt hab) (Nat.ne_of_lt hbc) he hw hcost).2⟩
  · have hcost : centeredWeight N w < centeredWeight N c :=
      (left_cheaper_iff hwc).mpr (by omega)
    exact Or.inr ⟨hcost, (signed_site_exchange hB ht ha hc hb hc
      (Nat.ne_of_gt hab) (Nat.ne_of_lt hbc) he hw hcost).2⟩

/-- When a+b exceeds N, the left exterior reflection is
feasible and strictly cheaper than c. -/
theorem left_outer_exchange {N : ℕ} {A : Finset ℕ} (hs : A ⊆ Finset.Icc 1 N)
    (hB : IsBh A 3) (ht : Terminal (centeredWeight N) N A)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a < b) (hbc : b < c)
    (hside : N < a + b) :
    (a+b-c) ∈ Finset.Icc 1 N ∧ centeredWeight N (a+b-c) < centeredWeight N c ∧
      (a+b-c) ∉ A ∧ ¬ IsBh (insert (a+b-c) (A.erase c)) 3 := by
  have hmax := (Finset.mem_Icc.mp (hs hc)).2
  have he : (a+b-c) + c = a+b := by omega
  have hw : (a+b-c) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcost : centeredWeight N (a+b-c) < centeredWeight N c :=
    (left_cheaper_iff (show a+b-c < c by omega)).mpr (by omega)
  exact ⟨hw, hcost, signed_site_exchange hB ht ha hb hc hc
    (Nat.ne_of_gt (lt_trans hab hbc)) (Nat.ne_of_gt hbc) he hw hcost⟩

/-- When b+c is at most N, the right exterior reflection is
feasible and strictly cheaper than a. -/
theorem right_outer_exchange {N : ℕ} {A : Finset ℕ} (hs : A ⊆ Finset.Icc 1 N)
    (hB : IsBh A 3) (ht : Terminal (centeredWeight N) N A)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a < b) (hbc : b < c)
    (hside : b + c ≤ N) :
    (b+c-a) ∈ Finset.Icc 1 N ∧ centeredWeight N (b+c-a) < centeredWeight N a ∧
      (b+c-a) ∉ A ∧ ¬ IsBh (insert (b+c-a) (A.erase a)) 3 := by
  have hmin := (Finset.mem_Icc.mp (hs ha)).1
  have he : (b+c-a) + a = b+c := by omega
  have hw : (b+c-a) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcost : centeredWeight N (b+c-a) < centeredWeight N a :=
    (right_cheaper_iff (show a < b+c-a by omega)).mpr (by omega)
  exact ⟨hw, hcost, signed_site_exchange hB ht hb hc ha ha
    (Nat.ne_of_lt hab) (Nat.ne_of_lt (lt_trans hab hbc)) he hw hcost⟩

end W872CenteredExchange
