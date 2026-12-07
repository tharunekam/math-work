module
prelude
public import PrimitiveGapExclusion

@[expose] public section
namespace Erdos41.SaturatedGapRigidity
open ListTripleBridge PrimitiveGapExclusion

def Gap (P : Nat → Prop) (d : Nat) : Prop :=
  ∃ u v, P u ∧ P v ∧ v=u+d

def Anchored (P : Nat → Prop) (x a : Nat) : Prop :=
  ∃ e b, P e ∧ P b ∧ a+e=b+x

private theorem support {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ z,z∈[a,b,c] → P z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

private theorem two_choices {P : Nat → Prop} (B : Unique P) {x a e b z : Nat}
    (outside : ¬P x) (ha : P a) (he : P e) (hb : P b) (hz : P z)
    (eq : a+e=b+x) (other : Anchored P x z) : z=a ∨ z=e := by
  obtain ⟨u,w,hu,hw,ez⟩ := other
  have ba : b≠a := by
    intro same
    have ex : e=x := by omega
    exact outside (ex ▸ he)
  have be : b≠e := by
    intro same
    have ax : a=x := by omega
    exact outside (ax ▸ ha)
  have perm := B [w,a,e] [b,z,u] (support hw ha he) (support hb hz hu)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have mem := perm.mem_iff.mpr (show b∈[b,z,u] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have neg : w=b := by omega
  subst w
  have two := perm.cons_inv
  have zm := two.mem_iff.mpr (show z∈[z,u] from .head _)
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using zm

/-- An external site has at most two anchors whose gap to it is an
already occupied site difference. -/
theorem no_three {P : Nat → Prop} (B : Unique P) {x a b c : Nat}
    (outside : ¬P x) (ha : P a) (hb : P b) (hc : P c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (aa : Anchored P x a) (bb : Anchored P x b) (cc : Anchored P x c) : False := by
  obtain ⟨e,t,he,ht,eq⟩ := aa
  have bpick := two_choices B outside ha he ht hb eq bb
  have cpick := two_choices B outside ha he ht hc eq cc
  omega

private theorem liftW {S Q : Nat → Prop} {d : Nat} (sub : ∀a,S a→Q a)
    (w : Witness S d) : Witness Q d := by
  obtain ⟨a,b,c,e,ha,hb,hc,he,four,eq⟩ := w
  exact ⟨a,b,c,e,sub _ ha,sub _ hb,sub _ hc,sub _ he,four,eq⟩

/-- Any B3 extension of three or more retained sites lies in the original
row when the survivor still witnesses every original non-gap. -/
theorem contained {P S Q : Nat → Prop} (B : Unique P) (BQ : Unique Q)
    (orig : ∀a,S a→P a) (kept : ∀a,S a→Q a)
    (complete : ∀ d,0<d → Gap P d ∨ Witness S d)
    {a b c : Nat} (ha : S a) (hb : S b) (hc : S c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (x : Nat) (hx : Q x) : P x := by
  apply Classical.byContradiction
  intro outside
  have anchor (v : Nat) (hv : S v) : Anchored P x v := by
    have ne : v≠x := fun eq => outside (eq ▸ orig v hv)
    rcases Nat.lt_or_ge x v with gt|le
    · rcases complete (v-x) (by omega) with gap|w
      · obtain ⟨u,t,hu,ht,eq⟩ := gap
        exact ⟨u,t,hu,ht,by omega⟩
      · exact False.elim (excludes BQ (liftW kept w) hx (kept v hv) (by omega))
    · rcases complete (x-v) (by omega) with gap|w
      · obtain ⟨u,t,hu,ht,eq⟩ := gap
        exact ⟨t,u,ht,hu,by omega⟩
      · exact False.elim (excludes BQ (liftW kept w) (kept v hv) hx (by omega))
  exact no_three B outside (orig _ ha) (orig _ hb) (orig _ hc)
    ab ac bc (anchor a ha) (anchor b hb) (anchor c hc)

end Erdos41.SaturatedGapRigidity
#print axioms Erdos41.SaturatedGapRigidity.no_three
#print axioms Erdos41.SaturatedGapRigidity.contained
