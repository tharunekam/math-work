import OMAReductions.R_mo_314229_R1

namespace OblongCertificate
open OMA.S_mo_314229

/-- The group, origin, and orientation of an oblong with a given index. -/
structure Entry (g : ℕ) where
  group : Fin (g+2)
  x : ℕ
  y : ℕ
  upright : Bool

def side {g : ℕ} (t : Fin (g+2) → ℕ) (e : Entry g) : ℕ :=
  2 * (t e.group + 1)

def Bounds {g : ℕ} (N : ℕ) (A : Finset ℕ) (t : Fin (g+2) → ℕ)
    (row : ℕ → Entry g) : Prop :=
  ∀ k : Fin (N+1), (k : ℕ) ∈ A →
    (row k).x + wd k (row k).upright ≤ side t (row k) ∧
    (row k).y + ht k (row k).upright ≤ side t (row k)

def Separated {g : ℕ} (N : ℕ) (A : Finset ℕ) (row : ℕ → Entry g) : Prop :=
  ∀ k l : Fin (N+1), (k : ℕ) ∈ A → (l : ℕ) ∈ A → k ≠ l →
    (row k).group = (row l).group →
    (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y

/-- All three premises admit kernel evaluation on literal tables. -/
theorem ofTables (N g : ℕ) (t : Fin (g+2) → ℕ) (row : ℕ → Entry g)
    (harea : ∀ i, (∑ k ∈ (Finset.Icc 1 N).filter (fun k => (row k).group = i),
      k * (k+1)) = (2 * (t i + 1)) * (2 * (t i + 1)))
    (hb : Bounds N (Finset.Icc 1 N) t row)
    (hsep : Separated N (Finset.Icc 1 N) row) : OMA.R_mo_314229_R1.H2 := by
  refine ⟨N, g, fun k => (row k).group, t, fun k => (row k).x,
    fun k => (row k).y, fun k => (row k).upright, harea, ?_, ?_⟩
  · intro k hk
    exact hb ⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩ hk
  · intro k hk l hl hne hgroup
    exact hsep ⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩
      ⟨l, Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) hgroup

end OblongCertificate
