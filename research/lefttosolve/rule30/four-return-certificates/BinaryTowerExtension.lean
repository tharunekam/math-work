prelude
import BinaryTowerInvariant

namespace Rule30BinaryTower

variable {A : Type u} [BinaryGroup A]
local infixl:65 " ⊻ " => Bool.xor

private theorem return_right (x h : A) : (x*h⁻¹)*h=x := by
  rw [BinaryGroup.assoc,BinaryGroup.inv_left,BinaryGroup.one_right]

private theorem undo_right (x h : A) : (x*h)*h⁻¹=x := by
  rw [BinaryGroup.assoc,BinaryGroup.inv_right,BinaryGroup.one_right]

private theorem carry_one (x h y : A) : (x*h)*y=(x*conj h y)*h := by
  simp only [conj,BinaryGroup.assoc,BinaryGroup.inv_left,BinaryGroup.one_right]

theorem extend_invariant {P H : A → Prop} (hp : Closed P) (hh : Closed H)
    (inc : ∀ x, H x → P x) {c : A → Bool} (hc : Character P c)
    (h : A) (hhH : H h) (phase : c h=true) (u : A → Bool)
    (hu : Character (kernel P c) u) (kill : ∀ x, H x → kernel P c x → u x=false)
    (nonzero : ∃ x, kernel P c x ∧ u x=true)
    (invariant : ∀ x, kernel P c x → u (conj h x)=u x) :
    ∃ f : A → Bool, Character P f ∧ (∀ x, H x → f x=false) ∧ ∃ x, P x ∧ f x=true := by
  let f := fun x => if c x then u (x*h⁻¹) else u x
  have ph := inc h hhH
  have kgroup := kernel_closed hp hc
  have sq : kernel P c (h*h) := ⟨hp.mul ph ph,by rw [hc _ _ ph ph,phase]; rfl⟩
  have zeroSq := kill _ (hh.mul hhH hhH) sq
  have low {x} (hx : kernel P c x) : f x=u x := by simp [f,hx.2]
  have high {x} (hx : kernel P c x) : f (x*h)=u x := by
    simp [f,hc _ _ hx.1 ph,hx.2,phase,undo_right]
  have strip {x} (px : P x) (hx : c x=true) : kernel P c (x*h⁻¹) :=
    ⟨hp.mul px (hp.inv ph),by rw [hc _ _ px (hp.inv ph),char_inv hp hc ph,hx,phase]; rfl⟩
  have split {x} (hx : P x) : ∃ k, kernel P c k ∧ (x=k ∨ x=k*h) := by
    cases a : c x with
    | false => exact ⟨x,⟨hx,a⟩,Or.inl rfl⟩
    | true => exact ⟨x*h⁻¹,strip hx a,Or.inr (return_right x h).symm⟩
  refine ⟨f,?_,?_,?_⟩
  · intro x y px py
    obtain ⟨k,hk,rfl|rfl⟩ := split px
    all_goals obtain ⟨l,hl,rfl|rfl⟩ := split py
    · rw [low (kgroup.mul hk hl),low hk,low hl,hu _ _ hk hl]
    · rw [←BinaryGroup.assoc,high (kgroup.mul hk hl),low hk,high hl,hu _ _ hk hl]
    · have hcj := kernel_conj hp hc ph hl
      rw [carry_one,high (kgroup.mul hk hcj),high hk,low hl,hu _ _ hk hcj,invariant _ hl]
    · have hcj := kernel_conj hp hc ph hl
      have eq : (k*h)*(l*h)=(k*conj h l)*(h*h) := by
        rw [←BinaryGroup.assoc,carry_one k h l,BinaryGroup.assoc]
      rw [eq,low (kgroup.mul (kgroup.mul hk hcj) sq),high hk,high hl,
        hu _ _ (kgroup.mul hk hcj) sq,zeroSq,hu _ _ hk hcj,invariant _ hl]
      cases u k <;> cases u l <;> rfl
  · intro x hx
    cases a : c x with
    | false => exact (low ⟨inc x hx,a⟩).trans (kill _ hx ⟨inc x hx,a⟩)
    | true =>
      have hk := strip (inc x hx) a
      change (if c x then u (x*h⁻¹) else u x)=false
      simp [a,kill _ (hh.mul hx (hh.inv hhH)) hk]
  · obtain ⟨x,hx,ne⟩ := nonzero
    exact ⟨x,hx.1,(low hx).trans ne⟩

#print axioms extend_invariant

end Rule30BinaryTower
