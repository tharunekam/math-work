prelude
import GreedyProfile
import Init.Data.Nat.Div.Lemmas

namespace DenseSidon.Blocks

open DenseSidon.Greedy

/-- Insert a positive Sidon block on multiples of a fresh radix. -/
def attach (P Q : Nat → Prop) (q x : Nat) : Prop := P x ∨ ∃ b, Q b ∧ x=q*b

private theorem digits_eq {q l l' h h' : Nat} (qp : 0<q)
    (low : l<q) (low' : l'<q) (eq : l+q*h=l'+q*h') : l=l' ∧ h=h' := by
  have r := congrArg (·%q) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt low'] at r
  have hmul : q*h=q*h' := by omega
  exact ⟨r,Nat.eq_of_mul_eq_mul_left qp hmul⟩

theorem sidon_attach {P Q : Nat → Prop} {M q : Nat} (ps : Sidon P) (qs : Sidon Q)
    (bounded : ∀ x, P x → 0<x ∧ x≤M) (positive : ∀ y, Q y → 0<y)
    (radix : 2*M<q) : Sidon (attach P Q q) := by
  have repr {x : Nat} (hx : attach P Q q x) :
      ∃ l h, x=l+q*h ∧ l≤M ∧ ((P l ∧ 0<l ∧ h=0) ∨ (l=0 ∧ Q h ∧ 0<h)) := by
    rcases hx with hx | ⟨b,hb,rfl⟩
    · exact ⟨x,0,by simp,(bounded x hx).2,Or.inl ⟨hx,(bounded x hx).1,rfl⟩⟩
    · exact ⟨0,b,by simp,Nat.zero_le _,Or.inr ⟨rfl,hb,positive _ hb⟩⟩
  intro a b c d ha hb hc hd same
  obtain ⟨u,U,rfl,hu,au⟩ := repr ha
  obtain ⟨v,V,rfl,hv,bv⟩ := repr hb
  obtain ⟨w,W,rfl,hw,cw⟩ := repr hc
  obtain ⟨z,Z,rfl,hz,dz⟩ := repr hd
  have parts : u+v=w+z ∧ U+V=W+Z := by
    apply digits_eq (q:=q) (by omega) (by omega) (by omega)
    simp only [Nat.mul_add]
    omega
  rcases au with ⟨up,upos,rfl⟩ | ⟨rfl,uQ,uPos⟩ <;>
    rcases bv with ⟨vp,vpos,rfl⟩ | ⟨rfl,vQ,vPos⟩ <;>
    rcases cw with ⟨wp,wpos,rfl⟩ | ⟨rfl,wQ,wPos⟩ <;>
    rcases dz with ⟨zp,zpos,rfl⟩ | ⟨rfl,zQ,zPos⟩
  all_goals simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at *
  case inl.inl.inl.inl => exact ps _ _ _ _ up vp wp zp parts.1
  case inr.inr.inr.inr =>
    rcases qs _ _ _ _ uQ vQ wQ zQ parts.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  all_goals obtain ⟨hl,hh⟩ := parts
  all_goals first | omega | simp_all

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.sidon_attach
