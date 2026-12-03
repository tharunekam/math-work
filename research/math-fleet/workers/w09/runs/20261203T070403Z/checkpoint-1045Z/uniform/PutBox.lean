import ComponentBox

namespace MO121687.TopBox
open MO121687.TopOrder MO121687.TopHinge
open Finset

/-- Both discrete put measures on their common integer denominator. -/
def scaledPut (g j u v : ℕ) : ℤ :=
  let L := 2*u+v
  let a := (g-1)^L * g^(3*g+2-L)
  let h := L*(g-1)^(L-1)*g^(3*g+2-L)
  if j=1 then (a : ℤ) - ((g-u)*(g-v)*g^(3*g) : ℕ)
  else ((2*a+h : ℕ) : ℤ) - ((g-u)*(2*g-v)*g^(3*g) : ℕ)

theorem scaledPut_eq {g u v j : ℕ} (hg : 0 < g) (hu : u ≤ g) (hv : v ≤ g)
    (hj : j ∈ ({1,2} : Finset ℕ)) :
    (scaledPut g j u v : ℚ) = (g : ℚ)^(3*g+2)*putGap g (2*u+v) 0 u v j := by
  let L := 2*u+v
  let M := 3*g+2
  have hle : L ≤ M := by dsimp [L,M]; omega
  have hnz : (g:ℚ) ≠ 0 := by positivity
  have hmiss : misses g = ((g:ℚ)-1)/g := by unfold misses hit; field_simp [hnz]
  have ha : ((g-1:ℕ)^L*g^(M-L) : ℕ) =
      (g:ℚ)^M*(misses g)^L := by
    rw [hmiss,div_pow]
    rw [show (g:ℚ)^M=(g:ℚ)^(M-L)*(g:ℚ)^L by rw [←pow_add]; congr 1; omega]
    push_cast
    rw [Nat.cast_sub (by omega : 1≤g)]
    field_simp [hnz]
  have hh : (L*(g-1:ℕ)^(L-1)*g^(M-L) : ℕ) =
      (g:ℚ)^M*(L:ℚ)*hit g*(misses g)^(L-1) := by
    by_cases hz : L=0
    · simp [hz]
    · rw [hmiss,div_pow]
      rw [show (g:ℚ)^M=(g:ℚ)^(M-L)*((g:ℚ)^(L-1)*g) by
        rw [←pow_succ,←pow_add]; congr 1; omega]
      push_cast
      rw [Nat.cast_sub (by omega : 1≤g)]
      unfold hit
      field_simp [hnz]
      <;> ring
  have h₁ : ((g-u)*(g-v)*g^(3*g) : ℕ) =
      (g:ℚ)^M*((1-(u:ℚ)/g)*(1-(v:ℚ)/g)) := by
    dsimp [M]
    push_cast
    rw [Nat.cast_sub hu,Nat.cast_sub hv,pow_add]
    field_simp [hnz]
    <;> ring
  have h₂ : ((g-u)*(2*g-v)*g^(3*g) : ℕ) =
      (g:ℚ)^M*((1-(u:ℚ)/g)*(2-(v:ℚ)/g)) := by
    dsimp [M]
    push_cast
    rw [Nat.cast_sub hu,Nat.cast_sub (by omega : v ≤ 2*g),pow_add]
    push_cast
    field_simp [hnz]
    <;> ring
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [putGap_one]
    unfold scaledPut
    simp only [ite_true,Int.cast_sub,Int.cast_natCast]
    change ((↑((g-1)^L*g^(M-L)) : ℚ) - _) = _
    rw [ha,h₁]
    ring
  · rw [putGap_two]
    unfold scaledPut
    simp only [show (2:ℕ) ≠ 1 by decide,ite_false,Int.cast_sub,Int.cast_natCast,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    norm_cast at ha hh h₂
    push_cast at ha hh h₂
    dsimp [L,M] at ha hh h₂
    rw [ha,hh,h₂]
    ring

end MO121687.TopBox
