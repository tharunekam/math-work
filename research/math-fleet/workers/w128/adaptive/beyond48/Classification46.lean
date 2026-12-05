import Exception45
import WindowBound90

namespace FourTermInterval.AffineCover.Classification46

abbrev Covered (s : Nat → Bool) (xs : List Nat) := ∀ x ∈ xs, s x = true

abbrev Outcome (s : Nat → Bool) :=
  count s 0 45 ≤ 23 ∨ Covered s Exception45.prefix0 ∨ Covered s Exception45.prefix1

abbrev Branch (yes no : List Nat) :=
  ∀ s : Nat → Bool, Free s 45 → Covered s yes →
    (∀ i ∈ no, s i = false) → Outcome s

theorem fromUpper {yes no : List Nat}
    (upper : ConditionalBranch bankWith32 45 23 yes no)
    (b32 : BankSound bankWith32) : Branch yes no :=
  fun s free hy hn => Or.inl (upper b32 s free hy hn)

theorem byPrefix0 {yes no : List Nat}
    (sub : ∀ i ∈ Exception45.prefix0, i ∈ yes) : Branch yes no :=
  fun _ _ hy _ => Or.inr (Or.inl (fun i hi => hy i (sub i hi)))

theorem byPrefix1 {yes no : List Nat}
    (sub : ∀ i ∈ Exception45.prefix1, i ∈ yes) : Branch yes no :=
  fun _ _ hy _ => Or.inr (Or.inr (fun i hi => hy i (sub i hi)))

theorem split {yes no : List Nat} (i : Nat)
    (on : Branch (i::yes) no) (off : Branch yes (i::no)) : Branch yes no := by
  intro s free hy hn
  cases h : s i with
  | true => exact on s free (by simpa [Covered, h] using hy) hn
  | false => exact off s free hy (by simpa [h] using hn)

private theorem reverse_free {s : Nat → Bool} {N : Nat} (h : Free s (N+1)) :
    Free (fun i => s (N-i)) (N+1) := by
  intro a d hd last h0 h1 h2 h3
  let endpt := N-(a+3*d)
  have a1 : endpt + d = N-(a+2*d) := by dsimp [endpt]; omega
  have a2 : endpt + 2*d = N-(a+d) := by dsimp [endpt]; omega
  have a3 : endpt + 3*d = N-a := by dsimp [endpt]; omega
  apply h endpt d hd (by dsimp [endpt]; omega) h3
  · exact a1 ▸ h2
  · exact a2 ▸ h1
  · exact a3 ▸ h0

private theorem reverse_count (s : Nat → Bool) (N first len : Nat) (inside : first+len ≤ N+1) :
    count (fun i => s (N-i)) first len = count s (N+1-(first+len)) len := by
  induction len generalizing first with
  | zero => rfl
  | succ r ih =>
    have tail := ih (first+1) (by omega)
    have eq : first+1+r=first+(r+1) := by omega
    have last : N+1-(first+(r+1))+r=N-first := by omega
    rw [eq] at tail
    change (if s (N-first) then 1 else 0) + _ = _
    rw [tail, count_append s _ r 1, last]
    simp only [count]
    omega

/-- If every size-24 first half incurs one of the two verified packing costs,
a 47-point set would force both of its halves to have at most 23 points. -/
theorem upper46 (classification : Branch [] []) {s : Nat → Bool} (free : Free s 90) :
    count s 0 90 ≤ 46 := by
  by_cases goal : count s 0 90 ≤ 46
  · exact goal
  have big : 46 < count s 0 90 := by omega
  have low (v : Nat → Bool) (hv : Free v 90) (over : 46 < count v 0 90) : count v 0 45 ≤ 23 := by
    have f45 : Free v 45 := by
      intro a d hd hend
      exact hv a d hd (by omega)
    rcases classification v f45 (by simp [Covered]) (by simp) with h | h | h
    · exact h
    · have := Exception45.ifPrefix0 hv h
      omega
    · have := Exception45.ifPrefix1 hv h
      omega
  have left := low s free big
  have rf := @reverse_free s 89 free
  have whole := reverse_count s 89 0 90 (by decide)
  have revbig : 46 < count (fun i => s (89-i)) 0 90 := by simpa only [whole] using big
  have right := low _ rf revbig
  rw [reverse_count s 89 0 45 (by decide)] at right
  have pieces := count_append s 0 45 45
  change count s 0 90 = count s 0 45 + count s 45 45 at pieces
  change count s 45 45 ≤ 23 at right
  omega


/-- Casting the interval in either direction reduces the target to the four
possible dense first-half counts and their suffix upper bounds. -/
theorem densitySweep
    (width45 : ∀ {v : Nat → Bool}, Free v 45 → count v 0 45 ≤ 24)
    (cost21 : ∀ {v : Nat → Bool}, Free v 90 → count v 0 45 = 21 → count v 45 45 ≤ 19)
    (cost22 : ∀ {v : Nat → Bool}, Free v 90 → count v 0 45 = 22 → count v 45 45 ≤ 18)
    (cost23 : ∀ {v : Nat → Bool}, Free v 90 → count v 0 45 = 23 → count v 45 45 ≤ 17)
    (cost24 : ∀ {v : Nat → Bool}, Free v 90 → count v 0 45 = 24 → count v 45 45 ≤ 16)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  have fromDense {v : Nat → Bool} (hv : Free v 90) (enough : 21 ≤ count v 0 45) :
      count v 0 90 ≤ 40 := by
    have short : Free v 45 := by
      intro a d hd hend
      exact hv a d hd (by omega)
    have top := width45 short
    have choices : count v 0 45 = 21 ∨ count v 0 45 = 22 ∨ count v 0 45 = 23 ∨ count v 0 45 = 24 := by omega
    have parts := count_append v 0 45 45
    change count v 0 90 = count v 0 45 + count v 45 45 at parts
    rcases choices with a | a | a | a
    · have := cost21 hv a; omega
    · have := cost22 hv a; omega
    · have := cost23 hv a; omega
    · have := cost24 hv a; omega
  by_cases left : 21 ≤ count s 0 45
  · exact fromDense free left
  by_cases right : 21 ≤ count s 45 45
  · have hf := @reverse_free s 89 free
    have rc := reverse_count s 89 0 45 (by decide)
    change count (fun i => s (89-i)) 0 45 = count s 45 45 at rc
    have den : 21 ≤ count (fun i => s (89-i)) 0 45 := by
      rw [rc]
      exact right
    have back := fromDense hf den
    rw [reverse_count s 89 0 90 (by decide)] at back
    exact back
  have parts := count_append s 0 45 45
  change count s 0 90 = count s 0 45 + count s 45 45 at parts
  omega

#print axioms densitySweep

#print axioms upper46
end FourTermInterval.AffineCover.Classification46
