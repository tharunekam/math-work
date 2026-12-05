import EmptyArcLift
import PrimePowerIntervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A function on selected columns with distinct derivatives along each nonzero shift
gives an integer Sidon set after the Chinese remainder isomorphism. -/

namespace W91.PartialCostasRuler

def distinctDerivatives {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (X : Set A) (f : A → B) : Prop :=
  ∀ a : A, a ≠ 0 → ∀ x ∈ X, x+a ∈ X → ∀ y ∈ X, y+a ∈ X →
    f (x+a)-f x = f (y+a)-f y → x=y

/-- Global injectivity of f is unnecessary: the horizontal displacement
already determines which derivative is being compared. -/
theorem graph_sidon {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (X : Set A) (f : A → B) (hf : distinctDerivatives X f) :
    IsSidon ((fun x => (x,f x)) '' X) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ hs
  have hA : x+z = y+w := congrArg Prod.fst hs
  have hB : f x+f z = f y+f w := congrArg Prod.snd hs
  by_cases hxy : x=y
  · subst y
    obtain rfl : z=w := add_left_cancel hA
    exact Or.inl ⟨rfl,rfl⟩
  · let a := x-y
    have hne : a ≠ 0 := sub_ne_zero.mpr hxy
    have hya : y+a=x := by dsimp [a]; abel
    have hza : z+a=w := by
      calc
        z+a = (x+z)-y := by dsimp [a]; abel
        _ = (y+w)-y := congrArg (fun u => u-y) hA
        _ = w := by abel
    have hinc : f (y+a)-f y = f (z+a)-f z := by
      rw [hya,hza]
      exact sub_eq_sub_iff_add_eq_add.mpr (hB.trans (add_comm _ _))
    have hyz : y=z := hf a hne y hy (by simpa only [hya] using hx)
      z hz (by simpa only [hza] using hw) hinc
    subst z
    obtain rfl : x=w := add_right_cancel (hA.trans (add_comm _ _))
    exact Or.inr ⟨rfl,rfl⟩

/-- Each defined column retains its mark. The product modulus has one
integer representative in the interval [1,m*n] for every residue. -/
theorem integer_interval {m n : ℕ} [NeZero (m*n)] (hcop : Nat.Coprime m n)
    (X : Finset (ZMod m)) (f : ZMod m → ZMod n)
    (hf : distinctDerivatives (X : Set (ZMod m)) f) :
    X.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (m*n)) := by
  classical
  let e := ZMod.chineseRemainder hcop
  let b : ZMod m ↪ ZMod (m*n) :=
    ⟨fun x => e.symm (x,f x), fun x y he => congrArg Prod.fst (e.symm.injective he)⟩
  let S := X.map b
  have hsidon : IsSidon (S : Set (ZMod (m*n))) := by
    have hg := graph_sidon (X : Set (ZMod m)) f hf
    have hmem (x : ZMod (m*n)) (hx : x ∈ S) :
        e x ∈ (fun u => (u, f u)) '' (X : Set (ZMod m)) := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨u,hu,(e.apply_symm_apply (u,f u)).symm⟩
    intro x hx y hy z hz w hw hs
    have he : e x+e z=e y+e w := by simpa only [map_add] using congrArg e hs
    rcases hg _ (hmem _ hx) _ (hmem _ hy) _ (hmem _ hz) _ (hmem _ hw) he with h | h
    · exact Or.inl ⟨e.injective h.1, e.injective h.2⟩
    · exact Or.inr ⟨e.injective h.1, e.injective h.2⟩
  have hb := W38.SingerWindows.full_ruler_from_empty_arc S hsidon 0
    (Nat.zero_le _) 0 (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  simpa only [S, Finset.card_map, Nat.sub_zero] using hb

/-- A graph missing at most d of the n−1 columns gives a lower
approximation to sqrt(N), uniformly throughout the indicated interval. -/
theorem floor_error {n N d : ℕ} [NeZero ((n-1)*n)] (hcop : Nat.Coprime (n-1) n)
    (hl : (n-1)*n ≤ N) (hu : N < (n+1)^2)
    (X : Finset (ZMod (n-1))) (f : ZMod (n-1) → ZMod n)
    (hf : distinctDerivatives (X : Set (ZMod (n-1))) f) (hcover : n-1 ≤ X.card+d) :
    Real.sqrt (N:ℝ) < (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ)+d+2 := by
  have hX := (integer_interval hcop X f hf).trans (W38.PrimePowerIntervals.max_interval_mono hl)
  have hn : n ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 N)+d+1 := by omega
  have hn' : (n:ℝ) ≤ (Finset.maxSidonSubsetCard (Finset.Icc 1 N):ℝ)+d+1 := by exact_mod_cast hn
  have hN : (N:ℝ) < ((n:ℝ)+1)^2 := by exact_mod_cast hu
  linarith [(Real.sqrt_lt' (by positivity : 0 < (n:ℝ)+1)).mpr hN]

/-- Consecutive domain and codomain sizes are automatically coprime.
The floor estimate has an additive loss of one beyond the missing columns. -/
theorem consecutive_floor_error (k N d : ℕ) [NeZero (k*(k+1))]
    (hl : k*(k+1) ≤ N) (hu : N < (k+1)*(k+2))
    (X : Finset (ZMod k)) (f : ZMod k → ZMod (k+1))
    (hf : distinctDerivatives (X : Set (ZMod k)) f) (hcover : k ≤ X.card+d) :
    N.sqrt ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 N)+d+1 := by
  have hcop : k.Coprime (k+1) := Nat.coprime_self_add_right.mpr (by simp)
  have hX := (integer_interval hcop X f hf).trans (W38.PrimePowerIntervals.max_interval_mono hl)
  have hsq : N < (k+2)^2 := by nlinarith
  have hroot : N.sqrt < k+2 := Nat.sqrt_lt'.2 hsq
  omega

end W91.PartialCostasRuler
