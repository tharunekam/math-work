prelude
import BinaryTowerExtension

namespace Rule30BinaryTower

variable {A : Type u} [BinaryGroup A]

/-- Each level records a binary character on the preceding common
stabilizer. The final common stabilizer contains only the identity. -/
inductive Tower : (A → Prop) → Prop
  | terminal (P : A → Prop) (single : ∀ x, P x → x=1) : Tower P
  | cut (P : A → Prop) (c : A → Bool) (hc : Character P c)
      (next : Tower (kernel P c)) : Tower P

def Detected (P H : A → Prop) : Prop :=
  ∃ f : A → Bool, Character P f ∧ (∀ x, H x → f x=false) ∧ ∃ x, P x ∧ f x=true

/-- Every proper subgroup that sits in a group with a terminating binary
stabilizer tower is detected by a nontrivial binary character. -/
theorem detect_proper_in_tower {P : A → Prop} (tower : Tower P) :
    ∀ H, Closed P → Closed H → (∀ x, H x → P x) → (∃ x, P x ∧ ¬H x) → Detected P H := by
  induction tower with
  | terminal P single =>
    rintro H _ hh _ ⟨x,hx,hn⟩
    exact False.elim (hn ((single x hx).symm ▸ hh.unit))
  | cut P c hc _ ih =>
    rintro H hp hh inc ⟨z,pz,nz⟩
    have hcH : Character H c := fun x y hx hy => hc x y (inc x hx) (inc y hy)
    have incl : ∀ x, kernel H c x → kernel P c x := fun x h => ⟨inc x h.1,h.2⟩
    have descend := ih (kernel H c) (kernel_closed hp hc) (kernel_closed hh hcH) incl
    by_cases high : ∃ h, H h ∧ c h=true
    · obtain ⟨h,hhH,phase⟩ := high
      have ph := inc h hhH
      have missing : ∃ k, kernel P c k ∧ ¬kernel H c k := by
        cases a : c z with
        | false => exact ⟨z,⟨pz,a⟩,fun hz => nz hz.1⟩
        | true =>
          refine ⟨z*h⁻¹,⟨hp.mul pz (hp.inv ph),?_⟩,?_⟩
          · rw [hc _ _ pz (hp.inv ph),char_inv hp hc ph,a,phase]; rfl
          · intro hz
            have restored := hh.mul hz.1 hhH
            rw [BinaryGroup.assoc,BinaryGroup.inv_left,BinaryGroup.one_right] at restored
            exact nz restored
      obtain ⟨f,hf,v,ne⟩ := descend missing
      obtain ⟨u,hu,kill,wit,stable⟩ := invariant_kernel_character hp hh hc h ph hhH phase f hf
        (fun x hx hk => v x ⟨hx,hk.2⟩) ne
      exact extend_invariant hp hh inc hc h hhH phase u hu kill wit stable
    · have lowH : ∀ x, H x → c x=false := by
        intro x hx
        cases a : c x with
        | false => rfl
        | true => exact False.elim (high ⟨x,hx,a⟩)
      by_cases ambient : ∃ x, P x ∧ c x=true
      · exact ⟨c,hc,lowH,ambient⟩
      · have toK : ∀ x, P x → kernel P c x := by
          intro x hx
          refine ⟨hx,?_⟩
          cases a : c x with
          | false => rfl
          | true => exact False.elim (ambient ⟨x,hx,a⟩)
        obtain ⟨f,hf,kill,x,hx,wit⟩ := descend ⟨z,toK z pz,fun hz => nz hz.1⟩
        exact ⟨f,fun x y px py => hf x y (toK x px) (toK y py),
          fun x hhx => kill x ⟨hhx,lowH x hhx⟩,x,hx.1,wit⟩

#print axioms detect_proper_in_tower

end Rule30BinaryTower
