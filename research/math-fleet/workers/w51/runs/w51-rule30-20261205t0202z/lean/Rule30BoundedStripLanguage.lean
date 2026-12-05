import Rule30StripLanguage

/-! A finite failure of the six-cell language test supplies an absolute
deadline for a mismatch at any singleton onset. Only the two finite clock
windows needed for masked western reconstruction enter the proof. -/

namespace W51.StripLanguage

open W51.MixedClock

private theorem shifted (w : List Bool) (q k : ℕ) : bit w (w.length*q+k) = bit w k := by
  unfold bit
  rw [Nat.add_mod]
  simp

private theorem observed_support (S : ℕ) (w : List Bool) (n : ℕ)
    (ticks : ∀ i < n, Rule30.centerColumn (S+i) = bit w i) :
    take (S+n) ∈ support w n := by
  induction n with
  | zero => exact Finset.mem_univ _
  | succ n ih =>
    have prev := ih (fun i hi => ticks i (by omega))
    change take ((S+n)+1) ∈ successors (bit w n) (support w n)
    rw [take_succ, ticks n (by omega)]
    cases Rule30.state (S+n) 7 with
    | false => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ prev)
    | true => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ prev)

private theorem white_separates (v x y : Bool) (h : (v || x) ≠ (v || y)) :
    v = false ∧ x ≠ y := by
  cases v <;> simp_all

/-- A failed test forces an actual discrepant bit at or before the
absolute age twice the beginning of block b+1. -/
theorem mismatch_by (w : List Bool) (hp : 0 < w.length) (b : ℕ)
    (reject : check w b = false) (N : ℕ) :
    ∃ k : ℕ, N+k ≤ 2*(N+w.length*(b+1)) ∧ Rule30.centerColumn (N+k) ≠ bit w k := by
  classical
  let p := w.length
  let T := N+p*b
  let U := N+p*(b+1)
  by_contra missing
  have clock_agrees (i : ℕ) (hi : N+i ≤ 2*U) : Rule30.centerColumn (N+i) = bit w i :=
    Classical.byContradiction fun bad => missing ⟨i,hi,bad⟩
  have aligned (q i : ℕ) (hi : N+p*q+i ≤ 2*U) :
      Rule30.centerColumn (N+p*q+i) = bit w i := by
    rw [Nat.add_assoc]
    exact (clock_agrees (p*q+i) (by omega)).trans (shifted w q i)
  have reach (q n : ℕ) (hn : N+p*q+n ≤ 2*U) : take (N+p*q+n) ∈ support w n :=
    observed_support (N+p*q) w n (fun i hi => aligned q i (by omega))
  have ages : T < U := by dsimp [T,U]; rw [Nat.mul_succ]; change 0 < p at hp; omega
  have clocks (k : ℕ) (hk : k ≤ U) : Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k) :=
    (aligned b k (by change T+k ≤ 2*U; omega)).trans
      (aligned (b+1) k (by change U+k ≤ 2*U; omega)).symm
  obtain ⟨k,hk,bad⟩ := masked_distinguishes_before T U ages clocks
  let j := k % p
  let q := k / p
  have hj : j < p := Nat.mod_lt _ hp
  have sum : j+p*q = k := Nat.mod_add_div k p
  have same : bit w k = bit w j := by simp [bit,j,p]
  have left : Rule30.centerColumn (T+k) = bit w j :=
    (aligned b k (by change T+k ≤ 2*U; omega)).trans same
  have right : Rule30.centerColumn (U+k) = bit w j :=
    (aligned (b+1) k (by change U+k ≤ 2*U; omega)).trans same
  change (Rule30.centerColumn (T+k) || (take (T+k)).one) ≠
    (Rule30.centerColumn (U+k) || (take (U+k)).one) at bad
  rw [left,right] at bad
  have both := white_separates _ _ _ bad
  have hT : N+p*q+(p*b+j) = T+k := by dsimp [T]; omega
  have hU : N+p*(q+1)+(p*b+j) = U+k := by dsimp [U]; simp only [Nat.mul_succ]; omega
  have x := reach q (p*b+j) (by rw [hT]; omega)
  have y := reach (q+1) (p*b+j) (by rw [hU]; omega)
  rw [hT] at x
  rw [hU] at y
  have pass : check w b = true := by
    apply decide_eq_true
    exact ⟨⟨j,hj⟩,both.1,_,_,x,y,both.2⟩
  rw [reject] at pass
  cases pass

end W51.StripLanguage
