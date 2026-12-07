import QuadProfile
import Mathlib

namespace Erdos132.QuadraticPalette
open Finset

theorem Frame.hit_symm (f : Frame) (p q : Profile) : f.hit p q = f.hit q p := by
  have he : f.pair p q = f.pair q p := by
    unfold Frame.pair Frame.form
    split <;> ring
  simp only [Frame.hit, he]

variable {α : Type*} [DecidableEq α]

def ordered (hit : α → α → Bool) (C : Finset α) : ℕ :=
  (C.offDiag.filter (fun e => hit e.1 e.2=true)).card

/-- A frame certificate may use either exhaustive clique search or a collection
of explicit orientations. Both certify the same physical implication. -/
def Frame.Budget (f : Frame) : Prop :=
  f.den≠0 → ∀ C : Finset Profile, (∀p∈C, p∈f.pool) →
    (∀p∈C, ∀q∈C, p≠q → f.adj p q=true) → ordered f.hit C≤2*C.card

def TargetBudget (d : K) : Prop :=
  (Frame.mk d 0 d true).Budget ∧
  ∀e∈palette, ∀m∈palette, (Frame.mk d e m false).Budget

end Erdos132.QuadraticPalette
