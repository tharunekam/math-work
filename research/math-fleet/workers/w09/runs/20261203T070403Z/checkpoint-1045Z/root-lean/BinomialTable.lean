import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Range
import Lean.Elab.Tactic.Omega

namespace MO121687.BinomialTable

def Valid (N K : ℕ) (t : ℕ → ℕ → ℕ) : Prop :=
  (∀ n ≤ N, t n 0 = 1) ∧
  (∀ k < K, t 0 (k+1) = 0) ∧
  (∀ n < N, ∀ k < K, t (n+1) (k+1) = t n k + t n (k+1))

def check (N K : ℕ) (t : ℕ → ℕ → ℕ) : Bool :=
  (List.range (N+1)).all (fun n => decide (t n 0 = 1)) &&
  (List.range K).all (fun k => decide (t 0 (k+1) = 0)) &&
  (List.range N).all (fun n => (List.range K).all (fun k =>
    decide (t (n+1) (k+1) = t n k + t n (k+1))))

theorem valid_of_check {N K : ℕ} {t : ℕ → ℕ → ℕ}
    (h : check N K t = true) : Valid N K t := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, and_assoc] at h
  rcases h with ⟨h0,hz,hs⟩
  exact ⟨fun n hn => h0 n (by omega),hz,hs⟩

theorem eq_choose {N K : ℕ} {t : ℕ → ℕ → ℕ} (h : Valid N K t)
    {n k : ℕ} (hn : n ≤ N) (hk : k ≤ K) : t n k = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa using h.1 0 (Nat.zero_le _)
    | succ k => simpa using h.2.1 k (by omega)
  | succ n ih =>
    cases k with
    | zero => simpa using h.1 (n+1) hn
    | succ k =>
      rw [h.2.2 n (by omega) k (by omega),ih (by omega) (by omega),
        ih (by omega) hk,Nat.choose_succ_succ]

end MO121687.BinomialTable
