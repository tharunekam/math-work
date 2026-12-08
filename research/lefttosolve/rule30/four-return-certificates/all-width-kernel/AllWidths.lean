prelude
import BinaryTowerInvariant
import PhysicalTimeCosets
import AffineControlDetection
import FaithfulControl
import Init.RCases
import Init.Data.List.Lemmas
-- prelude
-- import BinaryTowerInvariant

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
-- prelude
-- import BinaryTowerExtension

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
-- prelude
-- import BinaryTowerDetection
-- import IdleBlock
-- import Init.Data.List.Lemmas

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
-- prelude
-- import BinaryTowerAlgebra
-- import Init.RCases

namespace Rule30BinaryTower

structure FiniteMap (X : Type u) where
  forward : X → X
  backward : X → X
  left : ∀ x, backward (forward x)=x
  right : ∀ x, forward (backward x)=x

namespace FiniteMap

variable {X : Type u}

theorem ext_map {p q : FiniteMap X} (h : ∀ x, p.forward x=q.forward x) : p=q := by
  obtain ⟨f,a,la,ra⟩ := p
  obtain ⟨g,b,lb,rb⟩ := q
  change ∀ x, f x=g x at h
  have he := funext h
  subst g
  have back : a=b := by
    funext x
    calc a x = a (f (b x)) := congrArg a (rb x).symm
         _ = b x := la (b x)
  subst b
  rfl

private def compose (p q : FiniteMap X) : FiniteMap X where
  forward := p.forward ∘ q.forward
  backward := q.backward ∘ p.backward
  left := fun x => by change q.backward (p.backward (p.forward (q.forward x)))=x; rw [p.left,q.left]
  right := fun x => by change p.forward (q.forward (q.backward (p.backward x)))=x; rw [q.right,p.right]

private def reverse (p : FiniteMap X) : FiniteMap X := ⟨p.backward,p.forward,p.right,p.left⟩
private def identity : FiniteMap X := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

instance : BinaryGroup (FiniteMap X) where
  one := identity
  mul := compose
  inv := reverse
  assoc := fun _ _ _ => ext_map (fun _ => rfl)
  one_left := fun _ => ext_map (fun _ => rfl)
  one_right := fun _ => ext_map (fun _ => rfl)
  inv_left := fun p => ext_map p.left
  inv_right := fun p => ext_map p.right

theorem mul_action (g h : FiniteMap X) (x : X) : (g*h).forward x=g.forward (h.forward x) := rfl

theorem inv_action (g : FiniteMap X) (x : X) : (g⁻¹).forward x=g.backward x := rfl

end FiniteMap

private theorem pair_ext {A : Type u} {B : Type v} {x y : A × B} (l : x.1=y.1) (r : x.2=y.2) : x=y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a=c at l
  change b=d at r
  cases l
  cases r
  rfl

instance product_binary_group (A : Type u) (B : Type v) [BinaryGroup A] [BinaryGroup B] :
    BinaryGroup (A × B) where
  one := (1,1)
  mul := fun a b => (a.1*b.1,a.2*b.2)
  inv := fun a => (a.1⁻¹,a.2⁻¹)
  assoc := fun a b c => pair_ext (BinaryGroup.assoc a.1 b.1 c.1) (BinaryGroup.assoc a.2 b.2 c.2)
  one_left := fun a => pair_ext (BinaryGroup.one_left a.1) (BinaryGroup.one_left a.2)
  one_right := fun a => pair_ext (BinaryGroup.one_right a.1) (BinaryGroup.one_right a.2)
  inv_left := fun a => pair_ext (BinaryGroup.inv_left a.1) (BinaryGroup.inv_left a.2)
  inv_right := fun a => pair_ext (BinaryGroup.inv_right a.1) (BinaryGroup.inv_right a.2)

structure Phase where
  bit : Bool

instance : BinaryGroup Phase where
  one := ⟨false⟩
  mul := fun x y => ⟨Bool.xor x.bit y.bit⟩
  inv := id
  assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one_left := by rintro ⟨a⟩; cases a <;> rfl
  one_right := by rintro ⟨a⟩; cases a <;> rfl
  inv_left := by rintro ⟨a⟩; cases a <;> rfl
  inv_right := by rintro ⟨a⟩; cases a <;> rfl

#print axioms FiniteMap.ext_map
#print axioms FiniteMap.mul_action
#print axioms product_binary_group

end Rule30BinaryTower
-- prelude
-- import BinaryPermutation
-- import FaithfulControl

namespace Rule30Control

open Rule30Idle (Bits)
open Rule30BinaryTower (FiniteMap BinaryGroup Closed)

def legalPerm (w : Nat) (p : FiniteMap (Bits w)) : Prop :=
  ∃ gs : List Gate, All (Gate.valid w) gs ∧ ∀ x, p.forward x=action w (word gs) x

private theorem both_valid (w : Nat) : ∀ (l r : List Gate),
    All (Gate.valid w) l → All (Gate.valid w) r → All (Gate.valid w) (l++r)
  | [],_,_,hb => hb
  | g::gs,r,ha,hb => by
    intro x hx
    cases hx with
    | head => exact ha _ (.head _)
    | tail _ h => exact both_valid w gs r (fun y hy => ha y (.tail _ hy)) hb _ h

theorem legalPerm_closed (w : Nat) : Closed (legalPerm w) where
  unit := by
    refine ⟨[],?_,fun x => (pack_unpack w x).symm⟩
    intro g h
    cases h
  mul := by
    rintro p q ⟨l,hl,hp⟩ ⟨r,hr,hq⟩
    refine ⟨l++r,both_valid w l r hl hr,?_⟩
    intro x
    rw [FiniteMap.mul_action,hp,hq]
    change action w (word l) (pack w (word r (unpack w x)))=_
    rw [pack_action w _ (normal_of_word w l hl)]
    exact congrArg (pack w) (word_append l r (unpack w x)).symm
  inv := by
    rintro e ⟨gs,hg,he⟩
    obtain ⟨rs,sub,rev⟩ := inverse_word gs
    refine ⟨rs,(fun g hv => hg g (sub g hv)),?_⟩
    intro x
    have iden : e.forward (action w (word rs) x)=x := by
      rw [he]
      change action w (word gs) (pack w (word rs (unpack w x)))=x
      rw [pack_action w _ (normal_of_word w gs hg),rev,cancels_forward,pack_unpack]
    exact (congrArg e.backward iden).symm.trans (e.left _)

private def wordPermFrom (w : Nat) (gs rs : List Gate)
    (hv : All (Gate.valid w) gs) (hr : All (Gate.valid w) rs) (rev : word rs=back gs) :
    FiniteMap (Bits w) where
  forward := action w (word gs)
  backward := action w (word rs)
  left := by
    intro x
    change action w (word rs) (pack w (word gs (unpack w x)))=x
    rw [pack_action w _ (normal_of_word w rs hr),rev,cancels_backward,pack_unpack]
  right := by
    intro x
    change action w (word gs) (pack w (word rs (unpack w x)))=x
    rw [pack_action w _ (normal_of_word w gs hv),rev,cancels_forward,pack_unpack]

theorem exists_wordPerm (w : Nat) (gs : List Gate) (hg : All (Gate.valid w) gs) :
    ∃ p : FiniteMap (Bits w), ∀ x, p.forward x=action w (word gs) x := by
  obtain ⟨rs,sub,rev⟩ := inverse_word gs
  exact ⟨wordPermFrom w gs rs hg (fun g hv => hg g (sub g hv)) rev,fun _ => rfl⟩

noncomputable def wordPerm (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) :
    FiniteMap (Bits w) := Classical.choose (exists_wordPerm w gs hv)

theorem wordPerm_apply (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) :
    ∀ x, (wordPerm w gs hv).forward x=action w (word gs) x :=
  Classical.choose_spec (exists_wordPerm w gs hv)

theorem wordPerm_legal (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) :
    legalPerm w (wordPerm w gs hv) := ⟨gs,hv,wordPerm_apply w gs hv⟩

theorem legalPerm_triangular (w : Nat) (p : FiniteMap (Bits w)) (hp : legalPerm w p) :
    Rule30Idle.triangular w p.forward := by
  obtain ⟨gs,hg,he⟩ := hp
  rw [funext he]
  exact action_triangular w _ (normal_of_word w gs hg)

theorem wordPerm_append (w : Nat) (l r : List Gate) (hl : All (Gate.valid w) l)
    (hr : All (Gate.valid w) r) (hab : All (Gate.valid w) (l++r)) :
    wordPerm w (l++r) hab=wordPerm w l hl*wordPerm w r hr := by
  apply FiniteMap.ext_map
  intro x
  rw [FiniteMap.mul_action,wordPerm_apply,wordPerm_apply,wordPerm_apply]
  change _=action w (word l) (pack w (word r (unpack w x)))
  rw [pack_action w _ (normal_of_word w l hl)]
  exact congrArg (pack w) (word_append l r (unpack w x))

#print axioms legalPerm_closed
#print axioms wordPerm_apply
#print axioms legalPerm_triangular
#print axioms wordPerm_append

end Rule30Control
-- prelude
-- import PureLegalPermutation
-- import CharacterPairing

namespace Rule30Control

open Rule30Idle (Bits)
open Rule30BinaryTower (FiniteMap Character char_one)
local infixl:65 " ⊻ " => Bool.xor

private theorem singletonValid {w : Nat} {g : Gate} (h : Gate.valid w g) :
    All (Gate.valid w) [g] := by
  intro t ht
  cases ht with
  | head => exact h
  | tail _ h => cases h

private noncomputable def pureGateChar (w : Nat) (f : FiniteMap (Bits w) → Bool) (g : Gate) : Bool :=
  @dite Bool (Gate.valid w g) (Classical.propDecidable _)
    (fun h => f (wordPerm w [g] (singletonValid h))) (fun _ => false)

private theorem read_character_on_word (w : Nat) (f : FiniteMap (Bits w) → Bool)
    (hf : Character (legalPerm w) f) : ∀ gs (h : All (Gate.valid w) gs),
    signature (pureGateChar w f) gs=f (wordPerm w gs h)
  | [],h => by
    have unit : wordPerm w [] h=1 := FiniteMap.ext_map fun x =>
      (wordPerm_apply w [] h x).trans (pack_unpack w x)
    rw [unit,char_one (legalPerm_closed w) hf]
    rfl
  | g::gs,h => by
    have hg : Gate.valid w g := h g (.head _)
    have hl : All (Gate.valid w) gs := fun v hv => h v (.tail _ hv)
    have combined : wordPerm w (g::gs) h=wordPerm w [g] (singletonValid hg)*wordPerm w gs hl :=
      wordPerm_append w [g] gs (singletonValid hg) hl h
    change pureGateChar w f g ⊻ signature (pureGateChar w f) gs=_
    rw [read_character_on_word w f hf gs hl,combined,
      hf _ _ (wordPerm_legal w [g] _) (wordPerm_legal w gs hl)]
    simp [pureGateChar,hg]

theorem pure_gate_character (w : Nat) (f : FiniteMap (Bits w) → Bool) (hf : Character (legalPerm w) f) :
    ∃ χ : Gate → Bool, respects w χ ∧ ∀ gs (hv : All (Gate.valid w) gs), signature χ gs=f (wordPerm w gs hv) := by
  refine ⟨pureGateChar w f,?_,read_character_on_word w f hf⟩
  intro l r hl hr he
  rw [read_character_on_word w f hf l hl,read_character_on_word w f hf r hr]
  apply congrArg f
  apply FiniteMap.ext_map
  intro x
  exact (wordPerm_apply w l hl x).trans ((congrArg (fun v => action w v x) he).trans (wordPerm_apply w r hr x).symm)

#print axioms pure_gate_character

end Rule30Control
-- prelude
-- import PhysicalClockPrograms
-- import BinaryPermutation
-- import PureLegalPermutation

namespace Rule30PhysicalStrip

open Rule30Control (legalPerm legalPerm_closed legalPerm_triangular)
open Rule30BinaryTower (Closed FiniteMap Phase)
open Rule30Idle (Bits iter triangular_period)

theorem repeat_program {w T : Nat} {f : Bits w → Bits w} (prog : attainable w T f) :
    ∀ n, attainable w (n*T) (iter f n)
  | 0 => by
    rw [Nat.zero_mul]
    exact ⟨fun _ => false,fun _ => false,fun _ => rfl⟩
  | n+1 => by
    rw [Nat.succ_mul]
    exact attainable_comp (f:=iter f n) (g:=f) (repeat_program prog n) prog

def parityBit (n : Nat) : Bool := decide (n%2=1)

private theorem parity_add (m n : Nat) : parityBit (m+n)=Bool.xor (parityBit m) (parityBit n) := by
  have ma : m%2=0 ∨ m%2=1 := by omega
  have na : n%2=0 ∨ n%2=1 := by omega
  rcases ma with ma|ma <;> rcases na with na|na <;> simp [parityBit,Nat.add_mod,ma,na]

private theorem parity_odd_product (a n : Nat) (ha : a%2=1) : parityBit (a*n)=parityBit n := by
  simp [parityBit,Nat.mul_mod,ha]

def attainedSigned (w M : Nat) (g : FiniteMap (Bits w) × Phase) : Prop :=
  legalPerm w g.1 ∧ ∃ n, attainable w (n*M) g.1.forward ∧ g.2.bit=parityBit n

private theorem inverse_as_forward (w : Nat) (p : FiniteMap (Bits w)) (hp : legalPerm w p) :
    iter p.forward (2^(w+1)-1) = p.backward := by
  funext x
  have cycle : iter p.forward (2^(w+1)) x=x := by
    rw [Nat.pow_succ,Nat.mul_two,Rule30Idle.iter_add,
      triangular_period w _ (legalPerm_triangular w p hp),
      triangular_period w _ (legalPerm_triangular w p hp)]
  have pos : 0<2^(w+1) := Nat.pow_pos (by decide)
  have next : 2^(w+1)-1+1=2^(w+1) := by omega
  have right : p.forward (iter p.forward (2^(w+1)-1) x)=x := by
    change iter p.forward (2^(w+1)-1+1) x=x
    rw [next,cycle]
  exact (p.left _).symm.trans (congrArg p.backward right)

/-- Positive physical concatenations already form a subgroup. To invert a
program, repeat it an odd number of times using its dyadic period. -/
theorem attained_signed_closed (w M : Nat) : Closed (attainedSigned w M) where
  unit := by
    refine ⟨(legalPerm_closed w).unit,0,?_,rfl⟩
    rw [Nat.zero_mul]
    exact ⟨fun _ => false,fun _ => false,fun _ => rfl⟩
  mul := by
    rintro g h ⟨hg,n,gn,ge⟩ ⟨hh,m,hm,he⟩
    refine ⟨(legalPerm_closed w).mul hg hh,m+n,?_,?_⟩
    · rw [Nat.add_mul]
      exact attainable_comp (f:=h.1.forward) (g:=g.1.forward) hm gn
    · change Bool.xor g.2.bit h.2.bit=_
      rw [ge,he,Nat.add_comm,parity_add]
  inv := by
    rintro g ⟨hg,n,prog,phase⟩
    let k := 2^(w+1)-1
    have bound : 0<2^w := Nat.pow_pos (by decide)
    have odd : k%2=1 := by dsimp [k]; rw [Nat.pow_succ]; omega
    refine ⟨(legalPerm_closed w).inv hg,k*n,?_,?_⟩
    · rw [Nat.mul_assoc]
      have rep := repeat_program prog k
      change attainable w (k*(n*M)) g.1.backward
      rw [←inverse_as_forward w g.1 hg]
      exact rep
    · change g.2.bit=_
      rw [phase,parity_odd_product _ _ odd]

#print axioms repeat_program
#print axioms attained_signed_closed

end Rule30PhysicalStrip
-- prelude
-- import PureGateCharacter
-- import BinaryStabilizerTower
-- import AffineControlDetection

namespace Rule30PhysicalMask

open Rule30Control (Gate All word legalPerm wordPerm wordPerm_apply wordPerm_legal)
open Rule30Idle (Bits)
open Rule30Character (Signal)
open Rule30PhysicalStrip (evolve)
open Rule30BinaryTower (BinaryGroup FiniteMap Phase Tower Closed Character kernel)
local infixl:65 " ⊻ " => Bool.xor

abbrev SignedMap (w : Nat) := FiniteMap (Bits w) × Phase
def signedLegal (w : Nat) (g : SignedMap w) : Prop := legalPerm w g.1

theorem signed_legal_closed (w : Nat) : Closed (signedLegal w) where
  unit := (Rule30Control.legalPerm_closed w).unit
  mul := fun hg hh => (Rule30Control.legalPerm_closed w).mul hg hh
  inv := fun hg => (Rule30Control.legalPerm_closed w).inv hg

theorem signed_legal_tower (w : Nat) : Tower (signedLegal w) := by
  apply Tower.cut (signedLegal w) (fun x => x.2.bit) (fun _ _ _ _ => rfl)
  apply Rule30BinaryTower.triangular_stabilizer_tower w _ (fun x : SignedMap w => x.1.forward)
    (fun x hx => Rule30Control.legalPerm_triangular w x.1 hx.1)
    (fun _ _ _ _ _ => rfl)
  apply Tower.terminal
  rintro ⟨g,⟨b⟩⟩ ⟨hk,hfix⟩
  have e : g=1 := FiniteMap.ext_map hfix
  have f : b=false := hk.2
  cases e
  cases f
  rfl

def physicalSigned (w T : Nat) (g : SignedMap w) : Prop :=
  g.2.bit=true ∧ ∃ p q : Signal, ∀ x, g.1.forward x=evolve p q w x T

/-- Any subgroup of the concrete signed strip permutations that contains
all physical programs of this block length contains the entire legal group. -/
theorem physical_signed_generates (r m w : Nat) (clock : w≤2*2^r) (len : w≤2*(2^r*m))
    (H : SignedMap w → Prop) (closed : Closed H) (inc : ∀ g, H g → signedLegal w g)
    (blocks : ∀ g, signedLegal w g → physicalSigned w (2^r*m) g → H g) :
    ∀ g, signedLegal w g → H g := by
  intro missing legal
  apply Classical.byContradiction
  intro absent
  obtain ⟨f,hf,vanish,u,hu,nonzero⟩ := Rule30BinaryTower.detect_proper_in_tower
    (signed_legal_tower w) H (signed_legal_closed w) closed inc ⟨missing,legal,absent⟩
  let oneBit : Phase := ⟨true⟩
  let F := fun x : FiniteMap (Bits w) => f (x,1)
  have hF : Character (legalPerm w) F := fun x y hx hy =>
    hf (x,1) (y,1) hx hy
  let d := f (1,oneBit)
  have base := (Rule30Control.legalPerm_closed w).unit
  have split (x : FiniteMap (Bits w)) (hx : legalPerm w x) : f (x,oneBit)=F x ⊻ d := by
    have eq := hf (x,1) (1,oneBit) hx base
    change f (x*1,oneBit)=_ at eq
    rwa [BinaryGroup.one_right] at eq
  obtain ⟨χ,res,sig⟩ := Rule30Control.pure_gate_character w F hF
  have fixed : ∀ p q gs (hg : All (Gate.valid w) gs), word gs=drivenMap p q (2^r*m) w →
      Rule30Control.signature χ gs=d := by
    intro p q gs hg hz
    let x := wordPerm w gs hg
    have hx := wordPerm_legal w gs hg
    have hb : physicalSigned w (2^r*m) (x,oneBit) := by
      refine ⟨rfl,p,q,?_⟩
      intro z
      change (wordPerm w gs hg).forward z=_
      rw [wordPerm_apply,hz]
      change Rule30Control.pack w (drivenMap p q (2^r*m) w (Rule30Control.unpack w z))=_
      rw [driven_pack,Rule30Control.pack_unpack]
    have z := vanish (x,oneBit) (blocks _ hx hb)
    rw [split x hx] at z
    rw [sig _ hg]
    change F x=d
    cases a : F x <;> cases b : d <;> simp_all
  obtain ⟨hd,allZero⟩ := controls_have_no_constant_nonzero_character r m w clock len χ res d fixed
  have zero (x : FiniteMap (Bits w)) (hx : legalPerm w x) : F x=false := by
    obtain ⟨gs,hg,he⟩ := hx
    have same : x=wordPerm w gs hg := FiniteMap.ext_map (fun y => (he y).trans (wordPerm_apply w gs hg y).symm)
    exact (congrArg F same).trans ((sig gs hg).symm.trans (allZero gs hg))
  obtain ⟨x,⟨b⟩⟩ := u
  cases b with
  | false =>
    have z := zero x hu
    change F x=true at nonzero
    rw [z] at nonzero
    cases nonzero
  | true =>
    change f (x,oneBit)=true at nonzero
    rw [split x hu,zero x hu,hd] at nonzero
    cases nonzero

#print axioms signed_legal_tower
#print axioms physical_signed_generates

end Rule30PhysicalMask
-- prelude
-- import PositivePhysicalPrograms
-- import PurePhysicalGeneration
-- import PhysicalTimeCosets

namespace Rule30PhysicalMask

open Rule30Idle (Bits)
open Rule30Control (legalPerm)
open Rule30PhysicalStrip (attainable attainedSigned legalMap)
open Rule30BinaryTower (FiniteMap Phase)

theorem positive_reaches_all (r m w : Nat) (clock : w≤2*2^r) (len : w≤2*(2^r*m)) :
    ∀ g : SignedMap w, signedLegal w g → attainedSigned w (2^r*m) g := by
  apply physical_signed_generates r m w clock len _ (Rule30PhysicalStrip.attained_signed_closed w _)
  · exact fun _ h => h.1
  · rintro g hg ⟨bit,p,q,hit⟩
    refine ⟨hg,1,?_,bit⟩
    rw [Nat.one_mul]
    exact ⟨p,q,fun x => (hit x).symm⟩

/-- Every physical map with permitted coefficients is attained at each
sufficiently late block count. The controls work simultaneously on all inputs. -/
theorem every_legal_eventually (r m w : Nat) (clock : w≤2*2^r) (len : w≤2*(2^r*m))
    (f : Bits w → Bits w) (hf : legalMap w f) :
    ∃ N, ∀ n, N≤n → attainable w (n*(2^r*m)) f := by
  obtain ⟨gs,hg,eq⟩ := hf
  let p := Rule30Control.wordPerm w gs hg
  have same : p.forward=f := funext fun x => (Rule30Control.wordPerm_apply w gs hg x).trans (eq x).symm
  have sat := positive_reaches_all r m w clock len
  obtain ⟨_,L,loop,phase⟩ := sat (1,⟨true⟩) (Rule30Control.legalPerm_closed w).unit
  have odd : L%2=1 := by
    change true=decide (L%2=1) at phase
    exact of_decide_eq_true phase.symm
  obtain ⟨_,n,real,_⟩ := sat (p,1) (Rule30Control.wordPerm_legal w gs hg)
  rw [same] at real
  exact ⟨n+(2^w-1)*(L-1),Rule30PhysicalStrip.all_late_block_lengths odd loop
    (Rule30PhysicalStrip.dyadic_physical_idle w (2^r*m)) real⟩

private noncomputable def tables {X Y : Type} (ys : List Y) (d : Y) : List X → List (X → Y)
  | [] => [fun _ => d]
  | x::xs => ys.flatMap (fun b => (tables ys d xs).map (fun h v =>
      @ite Y (v=x) (Classical.propDecidable _) b (h v)))

private theorem complete_tables {X Y : Type} (ys : List Y) (d : Y) (full : ∀ y, y∈ys) (f : X → Y) :
    ∀ xs, ∃ h, h∈tables ys d xs ∧ ∀ v, v∈xs → h v=f v
  | [] => ⟨fun _ => d,.head _,fun _ no => by cases no⟩
  | x::xs => by
    obtain ⟨h,hm,agree⟩ := complete_tables ys d full f xs
    let k := fun v => @ite Y (v=x) (Classical.propDecidable _) (f x) (h v)
    refine ⟨k,List.mem_flatMap.mpr ⟨f x,full _,List.mem_map.mpr ⟨h,hm,rfl⟩⟩,?_⟩
    intro v hv
    by_cases e : v=x
    · cases e; simp [k]
    · have tail : v∈xs := (List.mem_cons.mp hv).resolve_left e
      simp [k,e,agree _ tail]

private theorem uniform_list {X : Type} (P : X → Prop) (Q : Nat → X → Prop)
    (h : ∀ x, P x → ∃ n, ∀ t, n≤t → Q t x) :
    ∀ xs : List X, ∃ N, ∀ t, N≤t → ∀ x, x∈xs → P x → Q t x
  | [] => ⟨0,fun _ _ _ none => by cases none⟩
  | x::xs => by
    obtain ⟨K,tail⟩ := uniform_list P Q h xs
    by_cases px : P x
    · obtain ⟨L,head⟩ := h x px
      refine ⟨K+L,?_⟩
      intro t ht v hv pv
      cases hv with
      | head => exact head t (by omega)
      | tail _ rest => exact tail t (by omega) v rest pv
    · refine ⟨K,?_⟩
      intro t ht v hv pv
      cases hv with
      | head => exact False.elim (px pv)
      | tail _ rest => exact tail t ht v rest pv

private def blankState : (w : Nat) → Bits w
  | 0 => ()
  | n+1 => (blankState n,false)

theorem every_legal_eventually_uniform (r m w : Nat) (clock : w≤2*2^r) (len : w≤2*(2^r*m)) :
    ∃ N, ∀ t, N≤t → ∀ f : Bits w → Bits w, legalMap w f → attainable w (t*(2^r*m)) f := by
  let states := Rule30BinaryTower.allStates w
  let functions := tables states (blankState w) states
  obtain ⟨N,hn⟩ := uniform_list (legalMap w) (fun t f => attainable w (t*(2^r*m)) f)
    (every_legal_eventually r m w clock len) functions
  refine ⟨N,?_⟩
  intro t ht f hf
  obtain ⟨g,hm,eq⟩ := complete_tables states (blankState w) (Rule30BinaryTower.all_states_complete w) f states
  have same : g=f := funext fun x => eq x (Rule30BinaryTower.all_states_complete w x)
  rw [←same] at hf ⊢
  exact hn t ht g hm hf

/-- The exact late-time law for every residual phase. The time threshold is
uniform in the desired map, the residual step, and the initial strip state. -/
theorem controlled_strip_all_widths (r w : Nat) (clock : w≤2*2^r) (rwBound : r≤w) :
    ∃ N, ∀ n, N≤n → ∀ s, s<2^r → ∀ f : Bits w → Bits w,
      attainable w (2^r*n+s) f ↔ ∃ g, legalMap w g ∧ f=Rule30PhysicalStrip.quietMap w s ∘ g := by
  have len : w≤2*(2^r*1) := by simpa using clock
  obtain ⟨N,h⟩ := every_legal_eventually_uniform r 1 w clock len
  have mul : 2^r*2^(w-r)=2^w := by rw [←Nat.pow_add,show r+(w-r)=w by omega]
  have upper : 2^r≤2^w := Nat.pow_le_pow_right (by decide) rwBound
  refine ⟨N,?_⟩
  intro n hn s hs f
  apply Rule30PhysicalStrip.late_clock_coset r n w s (2^(w-r)) N clock mul (by omega) hn _ f
  intro t ht g hg
  have certified := h t ht g hg
  simpa only [Nat.mul_one,Nat.mul_comm t] using certified

#print axioms positive_reaches_all
#print axioms every_legal_eventually
#print axioms every_legal_eventually_uniform
#print axioms controlled_strip_all_widths

end Rule30PhysicalMask
