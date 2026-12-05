import RegularOrders

/-! Replace disjoint old edges by one incident edge at each indexed port of a new vertex.
The matching may pair ports belonging to different new vertices. -/
namespace Ramsey552.PartialSwitch
open Ramsey552.EdgePentagons Ramsey552.RegularOrders

variable {V W : Type} {k : Nat}

def Cut (port : W × Fin k → V) (mate : W × Fin k → W × Fin k) (x y : V) : Prop :=
  ∃ q, x=port q ∧ y=port (mate q)

private theorem cut_symm {port : W × Fin k → V} {mate : W × Fin k → W × Fin k}
    (inv : ∀ q,mate (mate q)=q) {x y : V} (h : Cut port mate x y) : Cut port mate y x := by
  obtain ⟨q,rfl,rfl⟩ := h
  exact ⟨mate q,rfl,by rw [inv]⟩

private theorem cut_iff {port : W × Fin k → V} {mate : W × Fin k → W × Fin k}
    (unique : ∀ q q', port q=port q' → q=q') (q : W × Fin k) (y : V) :
    Cut port mate (port q) y ↔ y=port (mate q) := by
  constructor
  · rintro ⟨z,h,e⟩
    obtain rfl := unique q z h
    exact e
  · exact fun h => ⟨q,rfl,h⟩

def Adj (g : Graph V) (port : W × Fin k → V) (mate : W × Fin k → W × Fin k) :
    Sum V W → Sum V W → Prop
  | .inl x,.inl y => g.adj x y ∧ ¬ Cut port mate x y
  | .inl x,.inr s => ∃ i, port (s,i)=x
  | .inr s,.inl x => ∃ i, port (s,i)=x
  | .inr _,.inr _ => False

def graph (g : Graph V) (ambient : Graph (Sum V W))
    (port : W × Fin k → V) (mate : W × Fin k → W × Fin k)
    (inv : ∀ q,mate (mate q)=q)
    (old : ∀ x y, g.adj x y → ambient.adj (.inl x) (.inl y))
    (added : ∀ s i, ambient.adj (.inr s) (.inl (port (s,i)))) : Graph (Sum V W) where
  adj := Adj g port mate
  symm := by
    intro x y h
    cases x <;> cases y
    · exact ⟨g.symm h.1,fun z => h.2 (cut_symm inv z)⟩
    all_goals exact h
  loopless := by
    intro x h
    cases x with
    | inl x => exact g.loopless x h.1
    | inr _ => exact h
  unique := by
    have sub (x y : Sum V W) (h : Adj g port mate x y) : ambient.adj x y := by
      cases x <;> cases y
      · exact old _ _ h.1
      · obtain ⟨i,rfl⟩ := h;exact ambient.symm (added _ i)
      · obtain ⟨i,rfl⟩ := h;exact added _ i
      · exact h.elim
    intro x y a b neq xa ya xb yb
    exact ambient.unique neq (sub _ _ xa) (sub _ _ ya) (sub _ _ xb) (sub _ _ yb)

theorem degree {g : Graph V} (ambient : Graph (Sum V W))
    (port : W × Fin k → V) (mate : W × Fin k → W × Fin k)
    (inv : ∀ q,mate (mate q)=q)
    (old : ∀ x y, g.adj x y → ambient.adj (.inl x) (.inl y))
    (added : ∀ s i, ambient.adj (.inr s) (.inl (port (s,i))))
    (unique : ∀ q q', port q=port q' → q=q')
    (matched : ∀ q, g.adj (port q) (port (mate q))) (regular : Degree g k) :
    Degree (graph g ambient port mate inv old added) k := by
  classical
  intro x
  cases x with
  | inr s =>
    refine ⟨fun i => .inl (port (s,i)),?_,?_⟩
    · intro i j h;exact congrArg Prod.snd (unique _ _ (Sum.inl.inj h))
    · intro y
      cases y with
      | inl y => simp only [graph,Adj,Sum.inl.injEq]
      | inr _ => simp only [graph,Adj,Sum.inl_ne_inr,exists_false]
  | inl x =>
    by_cases used : ∃q, port q=x
    · obtain ⟨q,rfl⟩ := used
      obtain ⟨f,inj,onto⟩ := regular (port q)
      let partner := port (mate q)
      let change (i : Fin k) : Sum V W := if f i=partner then .inr q.1 else .inl (f i)
      refine ⟨change,?_,?_⟩
      · intro i j eq
        by_cases a : f i=partner <;> by_cases b : f j=partner
        · exact inj i j (a.trans b.symm)
        · simp [change,a,b] at eq
        · simp [change,a,b] at eq
        · exact inj i j (by simpa [change,a,b] using eq)
      · intro y
        cases y with
        | inl y =>
          change g.adj (port q) y ∧ ¬ Cut port mate (port q) y ↔ _
          rw [cut_iff unique]
          change g.adj (port q) y ∧ y≠partner ↔ _
          constructor
          · rintro ⟨hy,ne⟩
            obtain ⟨i,hi⟩ := (onto y).mp hy
            exact ⟨i,by simp [change,hi,ne]⟩
          · rintro ⟨i,h⟩
            by_cases a : f i=partner
            · simp [change,a] at h
            · have eq : f i=y := by simpa [change,a] using h
              exact ⟨(onto y).mpr ⟨i,eq⟩,eq ▸ a⟩
        | inr s =>
          change (∃ i, port (s,i)=port q) ↔ _
          constructor
          · rintro ⟨i,eq⟩
            have hs := congrArg Prod.fst (unique _ _ eq)
            obtain ⟨j,hj⟩ := (onto partner).mp (matched q)
            exact ⟨j,by simpa [change,hj] using (congrArg (Sum.inr (α:=V)) hs.symm)⟩
          · rintro ⟨i,h⟩
            by_cases a : f i=partner
            · have eq : q.1=s := by simpa [change,a] using h
              exact ⟨q.2,by rw [←eq]⟩
            · simp [change,a] at h
    · obtain ⟨f,inj,onto⟩ := regular x
      refine ⟨fun i => .inl (f i),fun i j h => inj i j (Sum.inl.inj h),?_⟩
      intro y
      cases y with
      | inl y =>
        have keep : ¬ Cut port mate x y := fun ⟨q,e,_⟩ => used ⟨q,e.symm⟩
        simpa only [graph,Adj,keep,not_false_eq_true,and_true,Sum.inl.injEq] using (onto y)
      | inr s =>
        have h : ¬ ∃ i, port (s,i)=x := fun ⟨i,e⟩ => used ⟨(s,i),e⟩
        simp only [graph,Adj,h,Sum.inl_ne_inr,exists_false]

#print axioms graph
#print axioms degree
end Ramsey552.PartialSwitch
