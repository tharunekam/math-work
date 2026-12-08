prelude
import BinaryTowerDetection
import IdleBlock
import Init.Data.List.Lemmas

namespace Rule30BinaryTower

variable {A : Type u} [BinaryGroup A]

open Rule30Idle (Bits triangular)
local infixl:65 " ⊻ " => Bool.xor

def allStates : (w : Nat) → List (Bits w)
  | 0 => [()]
  | w+1 => (allStates w).map (fun x => (x,false)) ++ (allStates w).map (fun x => (x,true))

theorem all_states_complete : ∀ w (x : Bits w), x∈allStates w
  | 0,() => .head _
  | w+1,(x,false) => List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,all_states_complete w x,rfl⟩))
  | w+1,(x,true) => List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,all_states_complete w x,rfl⟩))

def fixAll {X : Type} (P : A → Prop) (act : A → X → X) (g : A) : Prop :=
  P g ∧ ∀ x, act g x=x

def lowAction {w : Nat} (act : A → Bits (w+1) → Bits (w+1)) (g : A) (x : Bits w) : Bits w :=
  (act g (x,false)).1

def flipAt {w : Nat} (act : A → Bits (w+1) → Bits (w+1)) (g : A) (x : Bits w) : Bool :=
  (act g (x,false)).2

private theorem triangular_split {w} {f : Bits (w+1) → Bits (w+1)} (hf : triangular (w+1) f)
    (x : Bits w) (b : Bool) : f (x,b)= ((f (x,false)).1,b ⊻ (f (x,false)).2) := by
  obtain ⟨l,v,_,rfl⟩ := hf
  change (l x,b ⊻ v x)=(l x,b ⊻ (false ⊻ v x))
  cases v x <;> rfl

private theorem low_triangular {w} {f : Bits (w+1) → Bits (w+1)} (hf : triangular (w+1) f) :
    triangular w (fun x => (f (x,false)).1) := by
  obtain ⟨l,v,hl,rfl⟩ := hf
  exact hl

private theorem cut_sites {X : Type} (bit : A → X → Bool) (xs : List X) :
    ∀ P : A → Prop, (∀ x, x∈xs → Character P (fun a => bit a x)) →
    Tower (fun a => P a ∧ ∀ x, x∈xs → bit a x=false) → Tower P := by
  induction xs with
  | nil =>
    intro P _ done
    have eq : (fun a => P a ∧ ∀ x, x∈([] : List X) → bit a x=false)=P := by
      funext a
      apply propext
      exact ⟨And.left,fun ha => ⟨ha,fun _ h => by cases h⟩⟩
    exact eq ▸ done
  | cons x xs ih =>
    intro P hc done
    apply Tower.cut P (fun a => bit a x) (hc x (.head _))
    apply ih (kernel P (fun a => bit a x))
      (fun v hv g h hg hh => hc v (.tail _ hv) g h hg.1 hh.1)
    have eq : (fun a => P a ∧ ∀ v, v∈x::xs → bit a v=false)=
        (fun a => kernel P (fun a => bit a x) a ∧ ∀ v, v∈xs → bit a v=false) := by
      funext a
      apply propext
      constructor
      · rintro ⟨h,k⟩
        exact ⟨⟨h,k x (.head _)⟩,fun v hv => k v (.tail _ hv)⟩
      · rintro ⟨⟨h,hx⟩,hs⟩
        refine ⟨h,?_⟩
        intro v hv
        cases hv with
        | head => exact hx
        | tail _ hv => exact hs v hv
    exact eq ▸ done

/-- The all-state constraints can be added a bit at a time. A highest-site
flip is a character on the common stabilizer of the shorter strip. -/
theorem triangular_stabilizer_tower : ∀ (w : Nat) (P : A → Prop) (act : A → Bits w → Bits w),
    (∀ g, P g → triangular w (act g)) →
    (∀ g h, P g → P h → ∀ x, act (g*h) x=act g (act h x)) →
    Tower (fixAll P act) → Tower P
  | 0,P,act,_,_,done => by
    have eq : fixAll P act=P := by
      funext a
      exact propext ⟨And.left,fun ha => ⟨ha,fun x => @Subsingleton.elim Unit inferInstance _ _⟩⟩
    exact eq ▸ done
  | w+1,P,act,tr,mul,done => by
    let lower := lowAction act
    let bit := flipAt act
    have decomp (g : A) (hg : P g) (x : Bits w) (b : Bool) :
        act g (x,b)=(lower g x,b ⊻ bit g x) := triangular_split (tr g hg) x b
    apply triangular_stabilizer_tower w P lower (fun g hg => low_triangular (tr g hg))
    · intro g h hg hh x
      change (act (g*h) (x,false)).1=_
      have e := (mul g h hg hh (x,false)).trans ((congrArg (act g) (decomp h hh x false)).trans
        (decomp g hg (lower h x) (false ⊻ bit h x)))
      have first := congrArg (fun y : Bits (w+1) => y.1) e
      exact first
    · let Q := fixAll P lower
      apply cut_sites bit (allStates w) Q
      · intro x _ g h hg hh
        have e := congrArg Prod.snd ((mul g h hg.1 hh.1 (x,false)).trans
          ((congrArg (act g) (decomp h hh.1 x false)).trans (decomp g hg.1 _ _)))
        change bit (g*h) x=(false ⊻ bit h x) ⊻ bit g (lower h x) at e
        change bit (g*h) x=bit g x ⊻ bit h x
        rw [e,hh.2 x]
        cases bit h x <;> cases bit g x <;> rfl
      · have eq : fixAll P act=(fun g => Q g ∧ ∀ x, x∈allStates w → bit g x=false) := by
          funext g
          apply propext
          constructor
          · rintro ⟨hg,hfix⟩
            exact ⟨⟨hg,fun x => congrArg Prod.fst (hfix (x,false))⟩,
              fun x _ => congrArg Prod.snd (hfix (x,false))⟩
          · rintro ⟨⟨hg,hl⟩,hb⟩
            refine ⟨hg,?_⟩
            rintro ⟨x,b⟩
            rw [decomp g hg,hl x,hb x (all_states_complete w x)]
            cases b <;> rfl
        exact eq ▸ done

#print axioms all_states_complete
#print axioms triangular_stabilizer_tower

end Rule30BinaryTower
