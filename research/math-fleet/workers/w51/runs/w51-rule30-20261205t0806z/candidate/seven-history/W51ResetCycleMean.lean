import W51ResetPathExact

/-! A finite reset-cost bound excludes every faster cycle in sufficiently
wide abstract graphs. The width needed for a block of n+1 waits is explicit. -/
namespace W51.ResetCycleMean
open W51.BlackPairDelay W51.ResetPathExact

def span (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => span f start k+f (start+k)

private theorem append (f : Nat → Nat) (s n k : Nat) :
    span f s (n+k)=span f s n+span f (s+n) k := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    rw [Nat.add_succ,span,span,ih,Nat.add_assoc,show s+(n+k)=s+n+k by omega]

private theorem shift (f : Nat → Nat) (p : Nat) (clock : ∀ i, f (i+p)=f i) (s n : Nat) :
    span f (s+p) n=span f s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [span,span,ih,show s+p+n=(s+n)+p by omega,clock]

private theorem repeats (f : Nat → Nat) (p n : Nat) (clock : ∀ i, f (i+p)=f i) :
    span f 0 (p*n)=n*span f 0 p := by
  have move (j : Nat) : span f (p*j) p=span f 0 p := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ,shift f p clock,ih]
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [Nat.mul_succ,append,ih,Nat.zero_add,move,Nat.succ_mul]

private theorem block_bound (f : Nat → Nat) (len bound copies : Nat)
    (every : ∀ s, span f s len≤bound) : span f 0 (len*copies)≤copies*bound := by
  induction copies with
  | zero => simp [span]
  | succ n ih =>
    rw [Nat.mul_succ,append,Nat.succ_mul]
    exact Nat.add_le_add ih (every _)

/-- An experimental upper bound on all finite *concrete* words bounds
the mean of every periodic abstract delay trace, including any cycle
whose individual edges may use different exterior completions. -/
theorem cycle_bound (n w bound period : Nat) (wide : 7+11*n≤w)
    (finite : ∀ word : Fin (2^(7+11*n)), elapsed word.val (n+1)≤bound)
    (u : Nat → Nat) (edges : ∀ i, Edge w (u i) (u (i+1)))
    (clock : ∀ i, delay (u (i+period))=delay (u i)) :
    (n+1)*span (fun i => delay (u i)) 0 period≤period*bound := by
  let f := fun i => delay (u i)
  have each (s : Nat) : span f s (n+1)≤bound := by
    let k := 7+11*n
    let word : Fin (2^k) := ⟨u s%2^k,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let tail := fun i => u (s+i)
    have first : Agree (7+11*n) word.val (tail 0) := by
      simpa only [tail,Nat.add_zero] using mod_agree k (u s)
    have step (i : Nat) (_ : i<n) : Edge w (tail i) (tail (i+1)) := by
      simpa only [tail,show s+(i+1)=(s+i)+1 by omega] using edges (s+i)
    have same := realizes n w word.val tail wide first step
    have costs (j : Nat) (inside : j≤n+1) : span f s j=elapsed word.val j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [span,elapsed,ih (by omega)]
        exact congrArg (fun z => elapsed word.val j+z) (same j (by omega)).symm
    rw [costs (n+1) (Nat.le_refl _)]
    exact finite word
  have whole := block_bound f (n+1) bound period each
  rw [Nat.mul_comm (n+1) period,repeats f period (n+1) clock] at whole
  exact whole

#print axioms span
#print axioms cycle_bound
end W51.ResetCycleMean
