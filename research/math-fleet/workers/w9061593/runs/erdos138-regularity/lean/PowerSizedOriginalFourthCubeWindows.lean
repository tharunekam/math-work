import FourthCubePackedOriginalQuadraticWindows

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- The largest retained side meeting a polynomial host threshold always
comes within one integer step of the inverse power scale. -/
theorem largest_polynomial_original_side (C E p t : ℕ) (cp : 0<C) (ep : 0<E)
    (room : C*(t+1)^E≤p) :
    ∃ B : ℕ, t≤B ∧ C*(B+1)^E≤p ∧ p<C*(B+2)^E := by
  let P := fun k : ℕ => p<C*(k+1)^E
  have existsBad : ∃ k, P k := by
    refine ⟨p+1,?_⟩
    have grow : p+2≤(p+2)^E := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1≤p+2) (by omega : 1≤E)
    have extra : (p+2)^E≤C*(p+2)^E := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((p+2)^E) (by omega : 1≤C)
    change p<C*(p+2)^E
    omega
  let n := Nat.find existsBad
  have stop : p<C*(n+1)^E := Nat.find_spec existsBad
  have start : t<n := by
    by_contra! early
    have bound : C*(n+1)^E≤C*(t+1)^E :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    omega
  let B := n-1
  have succ : B+1=n := by dsimp only [B]; omega
  have low := Nat.find_min existsBad (show B<Nat.find existsBad by change B<n; omega)
  change ¬p<C*(B+1)^E at low
  have shift : B+2=n+1 := by omega
  exact ⟨B,by omega,Nat.le_of_not_gt low,by rwa [shift]⟩

/-- Every sufficiently large prime and every bounded real function with
the given genuine U4 mass give disjoint physical outer windows of side
L satisfying p<C(L+2)^E. Each retained outer window has a true terminal
quadratic correlation with internal window length at least a fixed power
of its own prime modulus, hence a fixed positive power of the old host. -/
theorem power_sized_fourth_cube_packed_original_windows (α : ℝ) (ap : 0<α) :
    ∃ β : ℝ, 0<β ∧ β≤1 ∧ (α≤1 → (α/2)^938402940405061582≤β) ∧ ∃ C E p₀ : ℕ, 0<C ∧ 0<E ∧
      ∀ (p : ℕ) [Fact p.Prime], p₀≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 4 → ZMod p,
        ∏ w : Fin 4 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L p' : ℕ) (b : Fin 2 → ZMod p) (q : ZMod p),
        p<C*(L+2)^E ∧ 0<L ∧ q≠0 ∧ 3*(2*L)≤p ∧ 8*(3*(2*L))*q.val≤p ∧
        ∃ pr : p'.Prime, 3*(2*L)<p' ∧ p'≤2*(3*(2*L)) ∧
          PackedOriginalQuadraticCorrelations p' L pr f b q β := by
  obtain ⟨β,bp,bu,gain,C,E,t,cp,ep,all⟩ := quantitative_fourth_cube_packed_original_windows α ap
  refine ⟨β,bp,bu,gain,C,E,C*(t+1)^E,cp,ep,?_⟩
  intro p inst large f hf high
  letI : Fact p.Prime := inst
  obtain ⟨B,bt,lo,hi⟩ := largest_polynomial_original_side C E p t cp ep large
  obtain ⟨L,p',b,q,wide,rest⟩ := all B p (by simpa only [max_eq_left bt] using lo) f hf high
  exact ⟨L,p',b,q,hi.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),rest⟩

end E138Regularity.Higher
