module

prelude
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

def fiber {α : Type} (f : α → Nat) (xs : List α) (k : Nat) : List α :=
  xs.filter fun x => decide (f x = k)

def accounted {α : Type} (f : α → Nat) (xs : List α) : Nat → Nat
  | 0 => 0
  | k+1 => accounted f xs k + (fiber f xs k).length

theorem accounted_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) (r : Nat) :
    accounted f (x::xs) r = accounted f xs r + if f x < r then 1 else 0 := by
  induction r with
  | zero => simp [accounted]
  | succ r ih =>
    simp only [accounted,ih]
    rcases Nat.lt_trichotomy (f x) r with h | h | h
    · have hn : f x ≠ r := by omega
      have hr : f x < r+1 := by omega
      simp [fiber,h,hn,hr]
      omega
    · simp [fiber,h]
      omega
    · have hn : f x ≠ r := by omega
      have h0 : ¬ f x < r := by omega
      have h1 : ¬ f x < r+1 := by omega
      simp [fiber,h0,h1,hn]

theorem accounted_all {α : Type} (f : α → Nat) (xs : List α) (r : Nat)
    (hr : ∀ x ∈ xs, f x < r) : accounted f xs r = xs.length := by
  induction xs with
  | nil => induction r with
    | zero => rfl
    | succ r ih => simpa [accounted,fiber] using ih
  | cons x xs ih =>
    have hx := hr x (List.mem_cons_self ..)
    rw [accounted_cons,if_pos hx,ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))]
    rfl

theorem heavy_of_accounted {α : Type} (f : α → Nat) (xs : List α) (r K : Nat)
    (h : r*K < accounted f xs r) : ∃ n < r, K < (fiber f xs n).length := by
  induction r with
  | zero => simp [accounted] at h
  | succ r ih =>
    change (r+1)*K < accounted f xs r + (fiber f xs r).length at h
    rw [Nat.succ_mul] at h
    cases Nat.lt_or_ge K (fiber f xs r).length with
    | inl yes => exact ⟨r,Nat.lt_succ_self _,yes⟩
    | inr no =>
      obtain ⟨n,hn,hf⟩ := ih (by omega)
      exact ⟨n,by omega,hf⟩

/-- The strict finite pigeonhole bound on an explicit list of tuples. -/
theorem exists_large_fiber {α : Type} (f : α → Nat) (xs : List α) (r K : Nat)
    (maps : ∀ x ∈ xs, f x < r) (large : r*K < xs.length) :
    ∃ n < r, K < (fiber f xs n).length :=
  heavy_of_accounted f xs r K (by rwa [accounted_all f xs r maps])

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.exists_large_fiber
