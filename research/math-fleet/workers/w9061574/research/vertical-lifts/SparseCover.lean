import DiagonalCover

/-! A sparse certificate for one-dimensional congruence covers and modular exponentiation. -/

namespace Erdos203Work.SparseCover

structure Row where
  a : ℕ
  e : ℕ
  d : ℕ

def Covers {N : ℕ} (rows : Fin N → Row) (M c : ℕ) : Prop :=
  ∀ t : ℕ, ∃ i, M*t+c ≡ (rows i).a [MOD (rows i).e]

theorem leaf {N M c : ℕ} (rows : Fin N → Row) (i : Fin N)
    (hm : M ≡ 0 [MOD (rows i).e]) (hc : c ≡ (rows i).a [MOD (rows i).e]) :
    Covers rows M c := by
  intro t
  refine ⟨i, ?_⟩
  simpa using (hm.mul_right t).add hc

theorem split {N M c : ℕ} (rows : Fin N → Row) (q : ℕ) (hq : 0 < q)
    (children : ∀ j : Fin q, Covers rows (M*q) (c+M*j.val)) : Covers rows M c := by
  intro t
  obtain ⟨i,hi⟩ := children ⟨t%q,Nat.mod_lt _ hq⟩ (t/q)
  have decomp := Nat.mod_add_div t q
  have eq : M*t+c = M*q*(t/q)+(c+M*(t%q)) := by
    calc
      M*t+c = M*(t%q+q*(t/q))+c := congrArg (fun n => M*n+c) decomp.symm
      _ = _ := by ring
  exact ⟨i,eq ▸ hi⟩

def powAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, d => 1%d
  | fuel+1, x, n, d =>
    if n=0 then 1%d else
      let y := powAux fuel x (n/2) d
      let z := (y*y)%d
      if n%2=0 then z else (z*x)%d

def powMod (x n d : ℕ) : ℕ := powAux 512 x n d

theorem powAux_correct (fuel x n d : ℕ) (small : n < 2^fuel) :
    x^n ≡ powAux fuel x n d [MOD d] := by
  induction fuel generalizing n with
  | zero =>
    have hn : n=0 := by simpa using small
    subst n
    simpa [powAux] using (Nat.mod_modEq 1 d).symm
  | succ fuel ih =>
    by_cases hn : n=0
    · subst n
      simpa [powAux] using (Nat.mod_modEq 1 d).symm
    · rw [powAux, if_neg hn]
      dsimp only
      have hsmall : n/2 < 2^fuel := by rw [pow_succ] at small; omega
      have hu := ih (n/2) hsmall
      have hh : x^(n/2+n/2) ≡ (powAux fuel x (n/2) d * powAux fuel x (n/2) d)%d [MOD d] := by
        rw [pow_add]
        exact (hu.mul hu).trans (Nat.mod_modEq _ _).symm
      split_ifs with even
      · calc
          x^n = x^(n/2+n/2) := congrArg (fun a : ℕ => x^a) (by omega)
          _ ≡ _ [MOD d] := hh
      · calc
          x^n = x^(n/2+n/2+1) := congrArg (fun a : ℕ => x^a) (by omega)
          _ = x^(n/2+n/2)*x := pow_succ _ _
          _ ≡ _ [MOD d] := (hh.mul_right x).trans (Nat.mod_modEq _ _).symm

theorem powMod_correct (x n d : ℕ) (small : n < 2^512) : x^n ≡ powMod x n d [MOD d] :=
  powAux_correct 512 x n d small

end Erdos203Work.SparseCover
