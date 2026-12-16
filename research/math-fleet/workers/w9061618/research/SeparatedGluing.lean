prelude
import BlockGluing

namespace DenseSidon.Blocks
open DenseSidon.Greedy

/-- Translate a finite block beyond all old pair sums. The spacing inside
the new block distinguishes mixed old/new sums without dilating the block. -/
def appendAt (P Q : Nat → Prop) (L x : Nat) : Prop := P x ∨ ∃ b, Q b ∧ x=L+b

theorem sidon_appendAt {P Q : Nat → Prop} {M L U : Nat} (ps : Sidon P) (qs : Sidon Q)
    (old : ∀ a, P a → a≤M) (new : ∀ b, Q b → b≤U)
    (oldSum : 2*M<L) (mixedSum : U+M<L)
    (separated : ∀ x y, Q x → Q y → x<y → x+M<y) : Sidon (appendAt P Q L) := by
  have mixed {a b x y : Nat} (ha : P a) (hb : P b) (hx : Q x) (hy : Q y)
      (sum : a+x=b+y) : a=b ∧ x=y := by
    have := old _ ha
    have := old _ hb
    by_cases lt : x<y
    · have := separated _ _ hx hy lt; omega
    by_cases gt : y<x
    · have := separated _ _ hy hx gt; omega
    omega
  intro a b c d ha hb hc hd eq
  rcases ha with ha | ⟨u,hu,rfl⟩ <;>
    rcases hb with hb | ⟨v,hv,rfl⟩ <;>
    rcases hc with hc | ⟨w,hw,rfl⟩ <;>
    rcases hd with hd | ⟨z,hz,rfl⟩
  case inl.inl.inl.inl => exact ps _ _ _ _ ha hb hc hd eq
  case inl.inr.inl.inr =>
    obtain ⟨h,t⟩ := mixed ha hc hv hz (by omega); omega
  case inl.inr.inr.inl =>
    obtain ⟨h,t⟩ := mixed ha hd hv hw (by omega); omega
  case inr.inl.inl.inr =>
    obtain ⟨h,t⟩ := mixed hb hc hu hz (by omega); omega
  case inr.inl.inr.inl =>
    obtain ⟨h,t⟩ := mixed hb hd hu hw (by omega); omega
  case inr.inr.inr.inr =>
    obtain h | h := qs _ _ _ _ hu hv hw hz (by omega) <;> omega
  all_goals
    repeat first
      | (have hh := old _ (by assumption); clear ‹P _›)
      | (have hh := new _ (by assumption); clear ‹Q _›)
    omega

end DenseSidon.Blocks
#print axioms DenseSidon.Blocks.sidon_appendAt
