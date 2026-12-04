import W19AlignedRounds
import W19CertificateSoundness

/-! Direct six-profile certificates for aligned round schedules X=Y++[last].
Y may have arbitrary length and may vary at every position. -/

namespace W19AlignedRounds

open W19ClockTraps W19EventModel W19GapTree

/-- When the marked leaves form an initial segment, their exact order
embedding is the inclusion preserving their index, even if a final physical
leaf is not marked for that decoration. -/
def prefixMarks (first : Event) (rest : List Event) (side : Bool)
    (k : ℕ) (hk : k ≤ rest.length)
    (hsel : ∀ j : Fin (rest.length+1),
      selected side (traceAt first rest j) = true ↔ j.val < k+1) :
    MarkedSubsequence first rest side k where
  index := Fin.castLEOrderEmb (Nat.succ_le_succ hk)
  range_iff j := by
    rw [hsel]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.isLt
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩

theorem prefixMarks_realizes (first : Event) (rest : List Event) (side : Bool)
    (k : ℕ) (hk : k ≤ rest.length)
    (hsel : ∀ j : Fin (rest.length+1),
      selected side (traceAt first rest j) = true ↔ j.val < k+1)
    (h : Fin k → ℕ) (hh : ∀ i, traceGaps rest (i.castLE hk) = h i) :
    RealizesProfile (prefixMarks first rest side k hk hsel) h := by
  intro i
  change intervalMax (traceGaps rest) (i.castLE hk).castSucc (i.castLE hk).succ = h i
  rw [adjacent_intervalMax, hh]

def heights (y : List ℕ) (last : ℕ) : PairProfile where
  n := y.length
  first i := y[i.val]?.getD last
  second i := y.get i

def profiles (y : List ℕ) (last : ℕ) : Profiles :=
  ⟨heights y last, heights y last, heights y last⟩

def remA (y : List ℕ) (t : ℕ) := y.map (both .a) ++ [both .a t]
def remB (y : List ℕ) (t : ℕ) := y.map (both .b) ++ [lastB t]
def remC (y : List ℕ) := y.map (both .c)

private theorem appendedGap {o : Owner} (y : List ℕ) (z : Event)
    (i : Fin (y.map (both o) ++ [z]).length) :
    traceGaps (y.map (both o) ++ [z]) i = y[i.val]?.getD z.gap := by
  by_cases hi : i.val < y.length
  · simp [traceGaps, List.get_eq_getElem, hi, both]
  · have heq : i.val = y.length := by
      have h := i.isLt
      simp at h
      omega
    simp [traceGaps, List.get_eq_getElem, heq]

private theorem prefixSelect (o : Owner) (y : List ℕ) (z : Event) (side : Bool)
    (j : Fin ((y.map (both o) ++ [z]).length+1)) :
    selected side (traceAt (both o 0) (y.map (both o) ++ [z]) j) = true ↔
      j.val < y.length+1 ∨ selected side z = true := by
  let full := (0::y).map (both o)
  change selected side ((full ++ [z]).get ⟨j.val, by simpa [full] using j.isLt⟩) = true ↔ _
  by_cases hj : j.val < y.length+1
  · have h' : j.val < full.length := by simpa [full] using hj
    rw [List.get_eq_getElem, List.getElem_append_left h']
    dsimp only [full]
    rw [List.getElem_map]
    cases side <;> simp [selected,both,hj]
  · have heq : j.val = y.length+1 := by
      have h := j.isLt
      simp at h
      omega
    simp [List.get_eq_getElem, full, heq]

private theorem allBound (y : List ℕ) (last K : ℕ)
    (hy : ∀ v ∈ y, 1 ≤ v ∧ v ≤ K) (ht : 1 ≤ last ∧ last ≤ K) (i : ℕ) :
    1 ≤ y[i]?.getD last ∧ y[i]?.getD last ≤ K := by
  by_cases hi : i < y.length
  · simpa [hi] using hy y[i] (List.getElem_mem _)
  · simpa [hi] using ht

def ownerA (y : List ℕ) (t K : ℕ) (hy : ∀ v ∈ y, 1 ≤ v ∧ v ≤ K)
    (ht : 1 ≤ t ∧ t ≤ K) :
    OwnerCertificate K .a (word y t) (y.length+1) (y.length+1)
      (heights y t).first (heights y t).first := by
  let s := remA y t
  have hlen : y.length+1 = s.length := by simp [s,remA]
  have sel (side : Bool) (j : Fin (s.length+1)) :
      selected side (traceAt (both .a 0) s j) = true ↔ j.val < y.length+1+1 := by
    change selected side (traceAt (both .a 0) (y.map (both .a) ++ [both .a t]) j) = true ↔ _
    rw [prefixSelect .a y (both .a t) side j]
    have hj : j.val < y.length + 1 + 1 := by simpa only [hlen] using j.isLt
    cases side <;> simp [selected,both,hj]
  have gap (i : Fin (y.length+1)) :
      traceGaps s (i.castLE hlen.le) = (heights y t).first i :=
    appendedGap y (both .a t) _
  refine ⟨both .a 0, s, ?_, rfl, ?_,
    prefixMarks _ _ _ _ hlen.le (sel false), prefixMarks _ _ _ _ hlen.le (sel true),
    prefixMarks_realizes _ _ _ _ _ _ _ gap, prefixMarks_realizes _ _ _ _ _ _ _ gap⟩
  · exact ownerTrace_A y t
  · intro i
    rw [show traceGaps s i = y[i.val]?.getD t from appendedGap y (both .a t) _]
    exact allBound y t K hy ht _

def ownerB (y : List ℕ) (t K : ℕ) (hy : ∀ v ∈ y, 1 ≤ v ∧ v ≤ K)
    (ht : 1 ≤ t ∧ t ≤ K) :
    OwnerCertificate K .b (word y t) y.length (y.length+1)
      (heights y t).second (heights y t).first := by
  let s := remB y t
  have hlen : y.length+1 = s.length := by simp [s,remB]
  have hle : y.length ≤ s.length := by omega
  have sel₀ (j : Fin (s.length+1)) :
      selected false (traceAt (both .b 0) s j) = true ↔ j.val < y.length+1 := by
    change selected false (traceAt (both .b 0) (y.map (both .b) ++ [lastB t]) j) = true ↔ _
    rw [prefixSelect .b y (lastB t) false j]
    simp [selected,lastB]
  have sel₁ (j : Fin (s.length+1)) :
      selected true (traceAt (both .b 0) s j) = true ↔ j.val < y.length+1+1 := by
    change selected true (traceAt (both .b 0) (y.map (both .b) ++ [lastB t]) j) = true ↔ _
    rw [prefixSelect .b y (lastB t) true j]
    have hj : j.val < y.length + 1 + 1 := by simpa only [hlen] using j.isLt
    simp [selected,lastB,hj]
  have gap₀ (i : Fin y.length) : traceGaps s (i.castLE hle) = (heights y t).second i := by
    rw [show traceGaps s (i.castLE hle) = y[i.val]?.getD t from appendedGap y (lastB t) _]
    simp [heights, i.isLt,List.get_eq_getElem]
  have gap₁ (i : Fin (y.length+1)) :
      traceGaps s (i.castLE hlen.le) = (heights y t).first i :=
    appendedGap y (lastB t) _
  refine ⟨both .b 0, s, ?_, rfl, ?_,
    prefixMarks _ _ _ _ hle sel₀, prefixMarks _ _ _ _ hlen.le sel₁,
    prefixMarks_realizes _ _ _ _ _ _ _ gap₀, prefixMarks_realizes _ _ _ _ _ _ _ gap₁⟩
  · exact ownerTrace_B y t
  · intro i
    rw [show traceGaps s i = y[i.val]?.getD t from appendedGap y (lastB t) _]
    exact allBound y t K hy ht _

def ownerC (y : List ℕ) (t K : ℕ) (hy : ∀ v ∈ y, 1 ≤ v ∧ v ≤ K) :
    OwnerCertificate K .c (word y t) y.length y.length
      (heights y t).second (heights y t).second := by
  let s := remC y
  have hlen : y.length = s.length := by simp [s,remC]
  have sel (side : Bool) (j : Fin (s.length+1)) :
      selected side (traceAt (both .c 0) s j) = true ↔ j.val < y.length+1 := by
    have hj : j.val < y.length+1 := by simpa only [hlen] using j.isLt
    change selected side (((0::y).map (both .c)).get ⟨j.val, by simpa [s,remC] using j.isLt⟩) = true ↔ _
    rw [List.get_eq_getElem, List.getElem_map]
    cases side <;> simp [selected,both,hj]
  have gap (i : Fin y.length) : traceGaps s (i.castLE hlen.le) = (heights y t).second i := by
    simp [s,remC,heights,traceGaps,both,List.get_eq_getElem]
    rfl
  refine ⟨both .c 0, s, ?_, rfl, ?_,
    prefixMarks _ _ _ _ hlen.le (sel false), prefixMarks _ _ _ _ hlen.le (sel true),
    prefixMarks_realizes _ _ _ _ _ _ _ gap, prefixMarks_realizes _ _ _ _ _ _ _ gap⟩
  · exact ownerTrace_C y t
  · intro i
    have hi : i.val < y.length := by simpa [s,remC] using i.isLt
    have he : traceGaps s i = y[i.val] := by
      change ((y.map (both .c))[i.val]).gap = _
      rw [List.getElem_map]
      rfl
    rw [he]
    exact hy _ (List.getElem_mem _)

/-- Every bounded positive word Y gives a certificate for all three pairs
with first profile Y followed by the last gap. No constancy of Y is needed. -/
def alignedCertificate (y : List ℕ) (t K : ℕ)
    (hy : ∀ v ∈ y, 1 ≤ v ∧ v ≤ K) (ht : 1 ≤ t ∧ t ≤ K) :
    Certificate K (profiles y t) (word y t) :=
  ⟨complete_word y t, ownerA y t K hy ht, ownerB y t K hy ht, ownerC y t K hy⟩

theorem aligned_sound (y : List ℕ) (t K : ℕ)
    (hy : ∀ v ∈ y, 1 ≤ v ∧ v ≤ K) (ht : 1 ≤ t ∧ t ≤ K) :
    ∃ cert : Certificate K (profiles y t) (word y t),
      Runs (terminalClocks (profiles y t)) zeroClocks (terminalClocks (profiles y t)) ∧
        OwnerGeometry cert.ownerA ∧ OwnerGeometry cert.ownerB ∧ OwnerGeometry cert.ownerC :=
  ⟨alignedCertificate y t K hy ht, (alignedCertificate y t K hy ht).sound⟩

end W19AlignedRounds
