import Rule30MaskedDeadline

/-! # Transfer from a finite eastern strip to periodic padded clock exclusion

The certificate can use a different compulsory length for every motif.
Admission is indexed by the number of completed blocks, the current motif,
the tick within the compulsory word and the physical age. A concrete
instance can realize admission by applying a strip mask to the physical row.
-/

namespace W51.MixedClock.Transfer

/-- Finite strip obligations, expressed in terms of their physical projections. -/
structure Certificate (M : Type*) where
  length : M → ℕ
  positive : ∀ m, 0 < length m
  bit : M → ℕ → Bool
  warmup : ℕ
  allowed : ℕ → M → ℕ → ℕ → Prop
  initial : ∀ m t, allowed 0 m 0 t
  tick : ∀ b m j t, j < length m → Rule30.centerColumn t = bit m j →
    allowed b m j t → allowed b m (j+1) (t+1)
  restart : ∀ b m m' t, allowed b m (length m) t → allowed (b+1) m' 0 t
  idle : ∀ b m t, Rule30.centerColumn t = false → allowed b m 0 t → allowed b m 0 (t+1)
  visible : M → ℕ → Bool
  stable : ∀ b m j t, warmup ≤ b → j < length m → allowed b m j t →
    (bit m j || Rule30.state t 1) = visible m j
  idleBit : Bool
  stable_idle : ∀ b m t, warmup ≤ b → allowed b m 0 t → Rule30.state t 1 = idleBit

/-- Initial physical offset of the indicated block. -/
def offset (lens : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => offset lens b + lens b

def blockLength {M : Type*} (C : Certificate M) (label : ℕ → M) (extra : ℕ → ℕ) (b : ℕ) : ℕ :=
  C.length (label b) + extra b

def follows {M : Type*} (C : Certificate M) (N : ℕ) (label : ℕ → M) (extra : ℕ → ℕ) : Prop :=
  ∀ b j : ℕ, j < blockLength C label extra b →
    Rule30.centerColumn (N + offset (blockLength C label extra) b + j) =
      if j < C.length (label b) then C.bit (label b) j else false

private theorem locate (lens : ℕ → ℕ) (pos : ∀ b, 0 < lens b) (B k : ℕ) :
    ∃ b j : ℕ, B ≤ b ∧ j < lens b ∧ offset lens B + k = offset lens b + j := by
  induction k with
  | zero => exact ⟨B, 0, Nat.le_refl _, pos B, rfl⟩
  | succ k ih =>
    obtain ⟨b, j, hb, hj, at_j⟩ := ih
    by_cases insideBlock : j+1 < lens b
    · exact ⟨b, j+1, hb, insideBlock, by omega⟩
    · exact ⟨b+1, 0, by omega, pos _, by change _ = (offset lens b + lens b) + 0; omega⟩

private theorem offset_period (lens : ℕ → ℕ) (p : ℕ) (hp : ∀ b, lens (b+p) = lens b) (b : ℕ) :
    offset lens (b+p) = offset lens b + offset lens p := by
  induction b with
  | zero => simp [offset]
  | succ b ih =>
    rw [show b+1+p = (b+p)+1 by omega]
    change offset lens (b+p) + lens (b+p) = (offset lens b + lens b) + offset lens p
    rw [ih, hp b]
    omega

private theorem offset_ge (lens : ℕ → ℕ) (pos : ∀ b, 0 < lens b) (b : ℕ) : b ≤ offset lens b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih => have h := pos b; change b+1 ≤ offset lens b + lens b; omega

section Trace

variable {M : Type*} {C : Certificate M} {N : ℕ} {label : ℕ → M} {extra : ℕ → ℕ}
  (hc : follows C N label extra)

private abbrev age (b : ℕ) := N + offset (blockLength C label extra) b

local notation "atBlock" => age (N := N) (C := C) (label := label) (extra := extra)

include hc

private theorem core (b : ℕ) (entry : C.allowed b (label b) 0 (atBlock b)) (j : ℕ) (hj : j ≤ C.length (label b)) :
    C.allowed b (label b) j (atBlock b+j) := by
  induction j with
  | zero => exact entry
  | succ j ih =>
    have hj' : j < C.length (label b) := by omega
    have wall := hc b j (by unfold blockLength; omega)
    rw [if_pos hj'] at wall
    exact C.tick b (label b) j _ hj' wall (ih (by omega))

private theorem pad (b : ℕ) (entry : C.allowed b (label b) 0 (atBlock b)) (k : ℕ) (hk : k ≤ extra b) :
    C.allowed (b+1) (label (b+1)) 0
      (atBlock b + C.length (label b) + k) := by
  induction k with
  | zero =>
    exact C.restart b (label b) (label (b+1)) _ (core hc b entry _ (Nat.le_refl _))
  | succ k ih =>
    have wall := hc b (C.length (label b)+k) (by unfold blockLength; omega)
    rw [if_neg (by omega : ¬ C.length (label b)+k < C.length (label b))] at wall
    apply C.idle (b+1) (label (b+1))
    · change Rule30.centerColumn ((atBlock b + C.length (label b)) + k) = false
      rw [Nat.add_assoc]
      exact wall
    · exact ih (by omega)

private theorem starts (b : ℕ) : C.allowed b (label b) 0
    (atBlock b) := by
  induction b with
  | zero => exact C.initial _ _
  | succ b ih =>
    simpa only [age, offset, blockLength, Nat.add_assoc] using pad hc b ih (extra b) (Nat.le_refl _)

private theorem observation (b j : ℕ) (hb : C.warmup ≤ b) (hj : j < blockLength C label extra b) :
    (Rule30.centerColumn (atBlock b+j) ||
      Rule30.state (atBlock b+j) 1) =
        if j < C.length (label b) then C.visible (label b) j else C.idleBit := by
  have wall := hc b j hj
  by_cases inside : j < C.length (label b)
  · rw [if_pos inside] at wall
    rw [if_pos inside, show Rule30.centerColumn (atBlock b+j) = C.bit (label b) j from wall]
    exact C.stable b (label b) j _ hb inside (core hc b (starts hc b) j (by omega))
  · rw [if_neg inside] at wall
    rw [if_neg inside, show Rule30.centerColumn (atBlock b+j) = false from wall, Bool.false_or]
    have h := pad hc b (starts hc b) (j - C.length (label b)) (by unfold blockLength at hj; omega)
    have boundary := C.stable_idle (b+1) (label (b+1)) _ (by omega) h
    have time : atBlock b + C.length (label b) + (j - C.length (label b)) = atBlock b + j := by omega
    rw [time] at boundary
    exact boundary

end Trace

/-- Every periodic choice of labels and extra white padding is excluded at every onset. -/
theorem excludes {M : Type*} (C : Certificate M) (N p : ℕ) (label : ℕ → M) (extra : ℕ → ℕ)
    (hp : 0 < p) (period_label : ∀ b, label (b+p) = label b)
    (period_extra : ∀ b, extra (b+p) = extra b) : ¬ follows C N label extra := by
  intro hc
  let lens := blockLength C label extra
  have pos (b : ℕ) : 0 < lens b := by
    have h := C.positive (label b)
    change 0 < C.length (label b) + extra b
    omega
  have lens_period (b : ℕ) : lens (b+p) = lens b := by
    simp only [lens, blockLength, period_label, period_extra]
  let T := N + offset lens C.warmup
  let U := T + offset lens p
  have ages : T < U := by have h := offset_ge lens pos p; dsimp [U]; omega
  have both (k : ℕ) :
      Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k) ∧
      (Rule30.centerColumn (T+k) || Rule30.state (T+k) 1) =
        (Rule30.centerColumn (U+k) || Rule30.state (U+k) 1) := by
    obtain ⟨b, j, hb, hj, loc⟩ := locate lens pos C.warmup k
    have cyc := offset_period lens p lens_period b
    have ht : T+k = N+offset lens b+j := by dsimp [T]; omega
    have hu : U+k = N+offset lens (b+p)+j := by dsimp [U,T]; omega
    have hj' : j < lens (b+p) := by simpa only [lens_period b] using hj
    have left := hc b j hj
    have right := hc (b+p) j hj'
    have lo := observation hc b j hb hj
    have ro := observation hc (b+p) j (by omega) hj'
    rw [period_label b] at right ro
    rw [ht, hu]
    exact ⟨left.trans right.symm, lo.trans ro.symm⟩
  obtain ⟨k, bad⟩ := masked_distinguishes T U ages (fun k => (both k).1)
  exact bad (both k).2

end W51.MixedClock.Transfer
