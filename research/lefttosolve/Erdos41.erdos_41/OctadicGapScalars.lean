module
prelude
public import GeometricThreshold

@[expose] public section
namespace Erdos41.OctadicGapScalars

private theorem index (r n : Nat) (hr : 0<r) : n≤r*8^n := by
  have small : ∀ m:Nat,m≤8^m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have pos : 0 < 8^m := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  have lower := Nat.mul_le_mul_right (8^n) hr
  rw [Nat.one_mul] at lower
  exact Nat.le_trans (small n) lower

private theorem square (r j : Nat) : (r*8^j)^2 = r^2*64^j := by
  rw [Nat.mul_pow,← Nat.pow_mul, Nat.mul_comm j 2,Nat.pow_mul]

theorem slow (G : Nat → Nat) (r p q : Nat) (hr : 0<r) (hp : 0<p) (lt : p<4*q)
    (step : ∀n,q*G (r*8^(n+1))≤p*G (r*8^n)) :
    ∀ K N : Nat, ∃ H,N≤H ∧ K*(G H)^3 < H^2 := by
  intro K N
  let g (n : Nat) := (G (r*8^n))^3
  have cmp := Nat.pow_lt_pow_left lt (by decide : 3 ≠ 0)
  rw [Nat.mul_pow] at cmp
  have next (n : Nat) : q^3*g (n+1)≤p^3*g n := by
    simpa only [g,Nat.mul_pow] using Nat.pow_le_pow_left (step n) 3
  obtain ⟨j,late,small⟩ := GeometricThreshold.slow g 64 (p^3) (q^3) (Nat.pow_pos hp) cmp next K N
  have enlarge := Nat.mul_le_mul_right (64^j) (Nat.pow_pos (n:=2) hr)
  rw [Nat.one_mul] at enlarge
  exact ⟨r*8^j,Nat.le_trans late (index r j hr),by rw [square]; exact Nat.lt_of_lt_of_le small enlarge⟩

theorem fast (G : Nat → Nat) (r p q : Nat) (hr : 0<r) (hq : 0<q) (lt : 4*q<p)
    (start : 0<G r) (step : ∀n,p*G (r*8^n)≤q*G (r*8^(n+1))) :
    ∀ K N : Nat, ∃ H,N≤H ∧ K*H^2 < (G H)^3 := by
  intro K N
  let g (n : Nat) := (G (r*8^n))^3
  have cmp := Nat.pow_lt_pow_left lt (by decide : 3 ≠ 0)
  rw [Nat.mul_pow] at cmp
  have next (n : Nat) : p^3*g n≤q^3*g (n+1) := by
    simpa only [g,Nat.mul_pow] using Nat.pow_le_pow_left (step n) 3
  have seed : 0<g 0 := by simpa only [g,Nat.pow_zero,Nat.mul_one] using Nat.pow_pos (n:=3) start
  have base : 0<64*q^3 := Nat.mul_pos (by decide) (Nat.pow_pos hq)
  obtain ⟨j,late,large⟩ := GeometricThreshold.fast g 64 (p^3) (q^3) base cmp seed next (K*r^2) N
  exact ⟨r*8^j,Nat.le_trans late (index r j hr),by rw [square,← Nat.mul_assoc]; exact large⟩

end Erdos41.OctadicGapScalars
#print axioms Erdos41.OctadicGapScalars.slow
#print axioms Erdos41.OctadicGapScalars.fast
