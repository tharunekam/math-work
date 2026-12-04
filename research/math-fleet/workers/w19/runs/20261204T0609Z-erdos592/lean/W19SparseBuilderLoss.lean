/- SPDX-License-Identifier: Apache-2.0
Sparsify all complete histories of an arbitrary labelled game after a
negative Builder outcome. The history cutoff lemma is due to @aliuyar1234
in the accepted Erdős 591 proof, upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19TwoPart5
import W19WeaveTokens
namespace W19SparseBuilderLoss
open Filter W19GamePrediction W19WeaveTokens W19MarkedCuts

def Spaced (g : ℕ→ℕ) (past : List ℕ) : List Event → Prop
  | [] => True
  | .cut::_ => False
  | .architect n::s => Spaced g (past++[n]) s
  | .builder n::s =>
    (∃ k,past.length≤k ∧ (∀ x∈past,x≤k) ∧ g k=n) ∧ Spaced g (past++[n]) s

private theorem childAfter (root : PairGame) (past : List ℕ) (n : ℕ) :
    root.position (past++[n])=(root.position past).child n := by
  induction past generalizing root with
  | nil => rfl
  | cons x xs ih => exact ih (root.child x)

private def allowed (f : ℕ→ℕ) (n : ℕ) : PairGame → Prop
  | .builder t => (PairGame.builder t).outcome f false → (t (f n)).outcome f false
  | _ => True

private theorem often (f : ℕ→ℕ) (r : PairGame) : ∀ᶠ n in atTop,allowed f n r := by
  cases r with
  | terminal | architect => exact .of_forall fun _ => trivial
  | builder t =>
    by_cases h : (PairGame.builder t).outcome f false
    · exact h.mono fun n good _ => good
    · exact .of_forall fun _ no => (h no).elim

theorem avoid {A : Type} (u : LabelledGame A) (P : A→Prop) (f : ℕ→ℕ)
    (lose : (u.score P).outcome f false) :
    ∃ h : ℕ→ℕ, StrictMono h ∧ ∀ (s : List Event) (a : A),
      Follows u s a → Spaced (f∘h) [] s → ¬P a := by
  let r := u.score P
  have cut (p : List ℕ) := eventually_atTop.mp (often f (r.position p))
  let cutoff (p : List ℕ) := (cut p).choose
  obtain ⟨h,hh,bound⟩ := Erdos591Proof.HeightTwoGame.thinCutoffs cutoff
  have walk {q : LabelledGame A} {s a} (w : Follows q s a) :
      ∀ p : List ℕ,r.position p=q.score P → (q.score P).outcome f false →
        Spaced (f∘h) p s → ¬P a := by
    induction w with
    | done a => exact fun _ _ wt _ => wt
    | @architect t n s a _ ih =>
      intro p he wt sp
      apply ih (p++[n]) (by rw [childAfter,he]; rfl) (wt n) sp
    | @builder t n s a _ ih =>
      intro p he wt sp
      obtain ⟨⟨k,kl,ke,eq⟩,next⟩ := sp
      have pass := (cut p).choose_spec (h k) (bound k p kl ke)
      rw [he] at pass
      have win := pass wt
      change f (h k)=n at eq
      rw [eq] at win
      exact ih (p++[n]) (by rw [childAfter,he]; rfl) win next
  exact ⟨h,hh,fun s a wh hs => walk wh [] rfl lose hs⟩

end W19SparseBuilderLoss
