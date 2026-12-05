import WindowBound90

namespace FourTermInterval.HalfSaturation

abbrev LocalCap (width cap : Nat) :=
  ∀ {s : Nat → Bool}, Free s width → count s 0 width ≤ cap

private theorem translated {s : Nat → Bool} {w b : Nat}
    (hb : LocalCap w b) (hf : Free s (w+w)) {t : Nat} (ht : t ≤ w) :
    count s t w ≤ b := by
  have h := hb (free_translate hf (start := t) (width := w) (by omega))
  simpa only [count_translate, Nat.add_zero] using h

/-- Attaining the two-block bound forces both halves to attain their common cap.
Every prefix of the second half then has at most the count of its first-half counterpart. -/
theorem halves_and_prefixes {s : Nat → Bool} {w b : Nat}
    (hb : LocalCap w b) (hf : Free s (w+w)) (full : b+b ≤ count s 0 (w+w)) :
    count s 0 w = b ∧ count s w w = b ∧
    ∀ t ≤ w, count s w t ≤ count s 0 t := by
  have hl := translated hb hf (t := 0) (Nat.zero_le w)
  have hr := translated hb hf (t := w) (Nat.le_refl w)
  rw [count_append, Nat.zero_add] at full
  refine ⟨by omega, by omega, ?_⟩
  intro t ht
  have mid := translated hb hf ht
  have lp := count_append s 0 t (w-t)
  have cross := count_append s t (w-t) t
  have h1 : t+(w-t)=w := by omega
  have h2 : (w-t)+t=w := by omega
  rw [h1, Nat.zero_add] at lp
  rw [h1, h2] at cross
  omega

private theorem parity_count (s : Nat → Bool) (i m : Nat) :
    count s (2*i) (2*m) =
      count (fun j => s (2*j)) i m + count (fun j => s (2*j+1)) i m := by
  induction m generalizing i with
  | zero => simp [count]
  | succ m ih =>
    have next := ih (i+1)
    rw [Nat.mul_succ 2 m]
    simp only [count]
    rw [show 2*i+1+1 = 2*(i+1) by omega, next]
    omega

private theorem parity_free {s : Nat → Bool} {w : Nat}
    (hf : Free s (w+w)) (p : Nat) (hp : p ≤ 1) :
    Free (fun j => s (2*j+p)) w := by
  intro a d hd last h0 h1 h2 h3
  apply hf (2*a+p) (2*d) (by omega) (by omega) h0
  · simpa only [show 2*a+p+2*d=2*(a+d)+p by omega] using h1
  · simpa only [show 2*a+p+2*(2*d)=2*(a+2*d)+p by omega] using h2
  · simpa only [show 2*a+p+3*(2*d)=2*(a+3*d)+p by omega] using h3

/-- The even and odd subsequences also attain their caps when the total is maximal. -/
theorem even_and_odd {s : Nat → Bool} {w b : Nat}
    (hb : LocalCap w b) (hf : Free s (w+w)) (full : b+b ≤ count s 0 (w+w)) :
    count (fun j => s (2*j)) 0 w = b ∧ count (fun j => s (2*j+1)) 0 w = b := by
  have ev := hb (parity_free hf 0 (by decide))
  simp only [Nat.add_zero] at ev
  have od := hb (parity_free hf 1 (by decide))
  have both := parity_count s 0 w
  rw [Nat.mul_zero, Nat.two_mul] at both
  omega

#print axioms halves_and_prefixes
#print axioms even_and_odd
end FourTermInterval.HalfSaturation
