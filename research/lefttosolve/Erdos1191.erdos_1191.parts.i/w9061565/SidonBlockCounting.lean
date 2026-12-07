import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace SidonBlockCounting

open Finset

/-- The diagonal remembers the mark. Other ordered pairs remember the
positive difference and the order of the two marks. -/
def pairCode (a b : ℕ) : ℕ ⊕ (ℕ × Bool) :=
  if a < b then Sum.inr (b-a,true)
  else if b < a then Sum.inr (a-b,false) else Sum.inl a

private theorem diff_unique {A : Set ℕ} (hs : IsSidon A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hcd : c < d) (he : b-a = d-c) : a=c ∧ b=d := by
  rcases hs b hb d hd c hc a ha (by omega) with h | h
  · exact ⟨h.2.symm, h.1⟩
  · omega

private theorem decode {A : Set ℕ} (hs : IsSidon A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (eqc : pairCode a b = pairCode c d) : a=c ∧ b=d := by
  rcases lt_trichotomy a b with ab | ab | ba <;> rcases lt_trichotomy c d with cd | cd | dc
  · exact diff_unique hs ha hb hc hd ab cd (by simpa [pairCode, ab, cd] using eqc)
  · subst d; simp [pairCode, ab] at eqc
  · simp [pairCode, ab, dc, dc.not_gt] at eqc
  · subst b; simp [pairCode, cd] at eqc
  · subst b; subst d; simpa [pairCode] using eqc
  · subst b; simp [pairCode, dc, dc.not_gt] at eqc
  · simp [pairCode, ba, ba.not_gt, cd] at eqc
  · subst d; simp [pairCode, ba, ba.not_gt] at eqc
  · exact (diff_unique hs hb ha hd hc ba dc (by
      simpa [pairCode, ba, ba.not_gt, dc, dc.not_gt] using eqc)).symm

/-- Each occupied block contributes the square of its population. Every
diagonal is charged to a distinct old mark. Every positive difference can
pay for at most two ordered pairs across all blocks combined. -/
theorem occupancy_square_sum {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (I : Finset ι)
    (Δ : Finset ℕ) (W : ι → Finset ℕ)
    (hs : IsSidon (A : Set ℕ))
    (inside : ∀ i ∈ I, W i ⊆ A)
    (owner : ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ W i, a ∈ W j → i=j)
    (covers : ∀ i ∈ I, ∀ a ∈ W i, ∀ b ∈ W i, a < b → b-a ∈ Δ) :
    (∑ i ∈ I, (W i).card^2) ≤ A.card + 2*Δ.card := by
  classical
  let S := I.sigma (fun i => (W i).product (W i))
  let T := A.disjSum (Δ.product (Finset.univ : Finset Bool))
  let f := fun p : Σ _ : ι, ℕ × ℕ => pairCode p.2.1 p.2.2
  have inject : Set.InjOn f (S : Set (Σ _ : ι, ℕ × ℕ)) := by
    rintro ⟨i,a,b⟩ hp ⟨j,c,d⟩ hq he
    obtain ⟨hi, ha, hb⟩ := (show i∈I ∧ a∈W i ∧ b∈W i by simpa [S] using hp)
    obtain ⟨hj, hc, hd⟩ := (show j∈I ∧ c∈W j ∧ d∈W j by simpa [S] using hq)
    obtain ⟨rfl,rfl⟩ := decode hs (inside _ hi ha) (inside _ hi hb)
      (inside _ hj hc) (inside _ hj hd) he
    obtain rfl := owner _ hi _ hj _ ha hc
    rfl
  have mapped : ∀ p ∈ S, f p ∈ T := by
    rintro ⟨i,a,b⟩ hp
    obtain ⟨hi, ha, hb⟩ := (show i∈I ∧ a∈W i ∧ b∈W i by simpa [S] using hp)
    rcases lt_trichotomy a b with ab | ab | ba
    · simpa [f,T,pairCode,ab] using covers i hi a ha b hb ab
    · subst b; simpa [f,T,pairCode] using inside i hi ha
    · simpa [f,T,pairCode,ba,ba.not_gt] using covers i hi b hb a ha ba
  have hc : S.card ≤ T.card := Finset.card_le_card_of_injOn f mapped inject
  simpa [S,T,Finset.card_sigma,Finset.card_product,pow_two,Nat.mul_comm] using hc

end SidonBlockCounting
