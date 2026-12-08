import CollisionBounds

namespace A154258.FibonacciOffsetCollision

open Nat

def Regular (i s t j : ℕ) : Prop :=
  t = j+2 ∧ ((i+1 = 2*t ∧ s+2 = i) ∨ (i = 2*t ∧ s+1 = i))

def Isolated (i s t j : ℕ) : Prop :=
  (i,s,t,j) = (5,3,3,2) ∨ (i,s,t,j) = (6,5,3,2) ∨
  (i,s,t,j) = (6,4,4,3) ∨ (i,s,t,j) = (7,6,4,3) ∨ (i,s,t,j) = (8,5,5,4)

private theorem large_collision (i s t j : ℕ) (hs : 2 ≤ s) (hsi : s<i)
    (hj : 2 ≤ j) (hjt : j<t) (ht : 6≤t)
    (he : fib i + fib j^2 = fib s + fib t^2) : Regular i s t j := by
  obtain ⟨y, rfl⟩ : ∃ y, t = y+3 := ⟨t-3,by omega⟩
  let k := 2*y+1
  have hk : k=2*y+1 := rfl
  obtain ⟨b₁,b₂,b₃⟩ := threeBounds y k (by omega) hk
  have gapSq : fib (y+3)^2 = fib (y+1)^2 + fib (k+3) := by
    have h := squareGap (y+1)
    have e : 2*(y+1)+2 = k+3 := by omega
    rw [e] at h
    exact h
  let d := fib (y+3)^2 - fib j^2
  have hjlo := Nat.pow_le_pow_left (Nat.fib_mono (show j ≤ y+2 by omega)) 2
  have hjhi := Nat.pow_le_pow_left (Nat.fib_mono (show j ≤ y+3 by omega)) 2
  have hd : d + fib j^2 = fib (y+3)^2 := Nat.sub_add_cancel hjhi
  have hg : d < 2*fib (k+1) ∨ fib (k+3) ≤ d := by
    by_cases q : j=y+2
    · subst j
      exact Or.inl (by omega)
    · have z := Nat.pow_le_pow_left (Nat.fib_mono (show j ≤ y+1 by omega)) 2
      exact Or.inr (by omega)
  have hpos : 0 < fib s := Nat.fib_pos.mpr (by omega)
  obtain ⟨loc,hd₂⟩ := locateOrdinary k i s d hpos hsi (by omega) (by omega) hg (by omega)
  have eqj : j = y+1 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with q|q
    · have z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).2 ((Nat.fib_lt_fib hj).2 q)
      omega
    · have z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).2 ((Nat.fib_lt_fib (show 2 ≤ y+1 by omega)).2 q)
      omega
  unfold Regular
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_table : ∀ (i s : Fin 13) (t j : Fin 6),
    2 ≤ (s:ℕ) → s.val<i.val → 2 ≤ j.val → j.val<t.val →
    fib i.val + fib j.val^2 = fib s.val + fib t.val^2 →
    Regular i.val s.val t.val j.val ∨ Isolated i.val s.val t.val j.val := by
  unfold Regular Isolated
  decide +kernel

theorem classify (i s t j : ℕ) (hs : 2≤s) (hsi : s<i) (hj : 2≤j) (hjt : j<t)
    (he : fib i + fib j^2 = fib s + fib t^2) :
    Regular i s t j ∨ Isolated i s t j := by
  by_cases large : 6≤t
  · exact Or.inl (large_collision i s t j hs hsi hj hjt large he)
  · have hib : i<13 := by
      by_contra! far
      obtain ⟨u, hu⟩ : ∃ u, i = u+2 := ⟨i-2,by omega⟩
      have su := Nat.fib_mono (show s≤u+1 by omega)
      have u₀ := Nat.fib_mono (show 11≤u by omega)
      have r : fib i = fib u + fib (u+1) := by rw [hu]; exact Nat.fib_add_two
      have t₀ := Nat.pow_le_pow_left (Nat.fib_mono (show t≤5 by omega)) 2
      have q₁ : fib 11=89 := by decide +kernel
      have q₂ : fib 5^2=25 := by decide +kernel
      omega
    exact small_table ⟨i,hib⟩ ⟨s,by omega⟩ ⟨t,by omega⟩ ⟨j,by omega⟩ hs hsi hj hjt he

private theorem regular_equality {i s t j : ℕ} (h : Regular i s t j) :
    fib i + fib j^2 = fib s + fib t^2 := by
  rcases h with ⟨rfl,h|h⟩
  · obtain ⟨hi,hs⟩ := h
    have rel : s+1=2*j+2 := by omega
    have rec : fib i = fib s + fib (2*j+2) := by
      rw [← hs, ← rel]
      exact Nat.fib_add_two
    rw [squareGap j,rec]
    omega
  · obtain ⟨hi,hs⟩ := h
    have rel : i=2*j+2+2 := by omega
    have rels : s=2*j+2+1 := by omega
    have rec : fib i = fib (2*j+2) + fib s := by
      rw [rel,rels]
      exact Nat.fib_add_two
    rw [squareGap j,rec]
    omega

theorem collision_iff (i s t j : ℕ) (hs : 2≤s) (hsi : s<i) (hj : 2≤j) (hjt : j<t) :
    fib i + fib j^2 = fib s + fib t^2 ↔ Regular i s t j ∨ Isolated i s t j := by
  refine ⟨classify i s t j hs hsi hj hjt, ?_⟩
  rintro (hr|hi)
  · exact regular_equality hr
  · rcases hi with h|h|h|h|h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> decide +kernel

#print axioms classify
#print axioms collision_iff

end A154258.FibonacciOffsetCollision
