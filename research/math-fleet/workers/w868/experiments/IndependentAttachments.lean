module
prelude
public import Init.Data.Sum.Basic
public import Init.RCases
public import Init.TacticsExtra

@[expose] public section

namespace W868.IndependentAttachments

universe u v
variable {B : Type u} {A : Type v}
variable (E : B → B → Prop) (N : A → B → Prop)

/-- Attach an independent family. New vertex a has precisely the base neighbours N a. -/
def attach : B ⊕ A → B ⊕ A → Prop
  | .inl b, .inl c => E b c
  | .inr a, .inl b | .inl b, .inr a => N a b
  | .inr _, .inr _ => False

def FourFree {V : Type u} (R : V → V → Prop) : Prop :=
  ∀ x y z w, R x y → R x z → R x w → R y z → R y w → R z w → False

def TriangleFreeOn (T : B → Prop) : Prop :=
  ∀ x y z, T x → T y → T z → E x y → E x z → E y z → False

/-- A common edge witnesses the four-clique created upon adjoining x y. -/
def CommonEdge {V : Type u} (R : V → V → Prop) (x y : V) : Prop :=
  ∃ u v, R x u ∧ R x v ∧ R y u ∧ R y v ∧ R u v

def Saturated {V : Type u} (R : V → V → Prop) : Prop :=
  ∀ x y, x ≠ y → ¬ R x y → CommonEdge R x y

theorem fourFree_attach_iff :
    FourFree (attach E N) ↔ FourFree E ∧ ∀ a, TriangleFreeOn E (N a) := by
  constructor
  · intro free
    constructor
    · intro x y z w
      exact free (.inl x) (.inl y) (.inl z) (.inl w)
    · intro a x y z
      exact free (.inr a) (.inl x) (.inl y) (.inl z)
  · rintro ⟨base,tri⟩ x y z w xy xz xw yz yw zw
    cases x <;> cases y <;> cases z <;> cases w
    all_goals first
      | exact base _ _ _ _ xy xz xw yz yw zw
      | exact tri _ _ _ _ xy xz xw yz yw zw
      | exact tri _ _ _ _ xy yz yw xz xw zw
      | exact tri _ _ _ _ xz yz zw xy xw yw
      | exact tri _ _ _ _ xw yw zw xy xz yz
      | exact xy
      | exact xz
      | exact xw
      | exact yz
      | exact yw
      | exact zw

private theorem commonEdge_swap {V : Type u} (R : V → V → Prop) (x y : V)
    (h : CommonEdge R x y) : CommonEdge R y x := by
  rcases h with ⟨p,q,xp,xq,yp,yq,pq⟩
  exact ⟨p,q,yp,yq,xp,xq,pq⟩

theorem common_base_iff (b c : B) :
    CommonEdge (attach E N) (.inl b) (.inl c) ↔
      CommonEdge E b c ∨ ∃ a d, N a b ∧ N a c ∧ E b d ∧ E c d ∧ N a d := by
  constructor
  · rintro ⟨p,q,bp,bq,cp,cq,pq⟩
    cases p with
    | inl p =>
      cases q with
      | inl q => exact Or.inl ⟨p,q,bp,bq,cp,cq,pq⟩
      | inr q => exact Or.inr ⟨q,p,bq,cq,bp,cp,pq⟩
    | inr p =>
      cases q with
      | inl q => exact Or.inr ⟨p,q,bp,cp,bq,cq,pq⟩
      | inr q => exact False.elim pq
  · rintro (⟨p,q,bp,bq,cp,cq,pq⟩ | ⟨a,d,ab,ac,bd,cd,ad⟩)
    · exact ⟨.inl p,.inl q,bp,bq,cp,cq,pq⟩
    · exact ⟨.inr a,.inl d,ab,bd,ac,cd,ad⟩

theorem common_mixed_iff (a : A) (b : B) :
    CommonEdge (attach E N) (.inr a) (.inl b) ↔
      ∃ p q, N a p ∧ N a q ∧ E b p ∧ E b q ∧ E p q := by
  constructor
  · rintro ⟨p,q,ap,aq,bp,bq,pq⟩
    cases p with
    | inr p => exact False.elim ap
    | inl p =>
      cases q with
      | inr q => exact False.elim aq
      | inl q => exact ⟨p,q,ap,aq,bp,bq,pq⟩
  · rintro ⟨p,q,ap,aq,bp,bq,pq⟩
    exact ⟨.inl p,.inl q,ap,aq,bp,bq,pq⟩

theorem common_new_iff (a f : A) :
    CommonEdge (attach E N) (.inr a) (.inr f) ↔
      ∃ p q, N a p ∧ N a q ∧ N f p ∧ N f q ∧ E p q := by
  constructor
  · rintro ⟨p,q,ap,aq,fp,fq,pq⟩
    cases p with
    | inr p => exact False.elim ap
    | inl p =>
      cases q with
      | inr q => exact False.elim aq
      | inl q => exact ⟨p,q,ap,aq,fp,fq,pq⟩
  · rintro ⟨p,q,ap,aq,fp,fq,pq⟩
    exact ⟨.inl p,.inl q,ap,aq,fp,fq,pq⟩

/-- The exact saturation tests for old pairs, mixed pairs, and distinct new pairs. -/
theorem saturated_attach_iff :
    Saturated (attach E N) ↔
      (∀ b c, b ≠ c → ¬ E b c →
        CommonEdge E b c ∨ ∃ a d, N a b ∧ N a c ∧ E b d ∧ E c d ∧ N a d) ∧
      (∀ a b, ¬ N a b → ∃ p q, N a p ∧ N a q ∧ E b p ∧ E b q ∧ E p q) ∧
      (∀ a f, a ≠ f → ∃ p q, N a p ∧ N a q ∧ N f p ∧ N f q ∧ E p q) := by
  constructor
  · intro sat
    refine ⟨?_,?_,?_⟩
    · intro b c ne miss
      exact (common_base_iff E N b c).mp
        (sat (.inl b) (.inl c) (fun h => ne (Sum.inl.inj h)) miss)
    · intro a b miss
      exact (common_mixed_iff E N a b).mp
        (sat (.inr a) (.inl b) (by intro h; cases h) miss)
    · intro a f ne
      exact (common_new_iff E N a f).mp
        (sat (.inr a) (.inr f) (fun h => ne (Sum.inr.inj h)) (fun h => h))
  · rintro ⟨old,mixed,fresh⟩ x y ne miss
    cases x with
    | inl b =>
      cases y with
      | inl c =>
        exact (common_base_iff E N b c).mpr
          (old b c (fun h => ne (congrArg Sum.inl h)) miss)
      | inr a =>
        exact commonEdge_swap _ _ _ ((common_mixed_iff E N a b).mpr (mixed a b miss))
    | inr a =>
      cases y with
      | inl b => exact (common_mixed_iff E N a b).mpr (mixed a b miss)
      | inr f =>
        exact (common_new_iff E N a f).mpr
          (fresh a f (fun h => ne (congrArg Sum.inr h)))

#print axioms W868.IndependentAttachments.fourFree_attach_iff
#print axioms W868.IndependentAttachments.saturated_attach_iff

end W868.IndependentAttachments
