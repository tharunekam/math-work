import Init

namespace E107.TwoStep

/-- Each of the two mixed families connects all source terminals and all destination
terminals with the same initial label. -/
structure Families (Vertex Label : Type) where
  ordered : Vertex → Vertex → Prop
  posThree : Label → Vertex → Prop
  negThree : Label → Vertex → Prop
  two : Label → Vertex → Prop
  negFour : Label → Vertex → Prop

variable {V I : Type}

def Edge (F : Families V I) (p q : V) : Prop :=
  F.ordered p q ∨ (∃ a, F.posThree a p ∧ F.negThree a q) ∨
    ∃ a, F.two a p ∧ F.negFour a q

def Extend (F : Families V I) (S : V → Prop) (q : V) : Prop :=
  S q ∨ ∃ p, S p ∧ Edge F p q

/-- The two flags per initial label are the auxiliary variables in the layered CNF. -/
def Rows (F : Families V I) (S T : V → Prop) : Prop :=
  (∀ p, S p → T p) ∧ (∀ p q, S p → F.ordered p q → T q) ∧
  ∃ threeFlag twoFlag : I → Prop,
    (∀ a p, S p → F.posThree a p → threeFlag a) ∧
    (∀ a q, threeFlag a → F.negThree a q → T q) ∧
    (∀ a p, S p → F.two a p → twoFlag a) ∧
    (∀ a q, twoFlag a → F.negFour a q → T q)

theorem rows_iff (F : Families V I) (S T : V → Prop) :
    Rows F S T ↔ ∀ q, Extend F S q → T q := by
  constructor
  · rintro ⟨stay,ord,f3,f2,raise3,lower3,raise2,lower2⟩ q h
    rcases h with h | ⟨p,hp,edge⟩
    · exact stay q h
    · rcases edge with ho | ⟨a,up,down⟩ | ⟨a,up,down⟩
      · exact ord p q hp ho
      · exact lower3 a q (raise3 a p hp up) down
      · exact lower2 a q (raise2 a p hp up) down
  · intro step
    refine ⟨fun p hp => step p (Or.inl hp),
      fun p q hp ho => step q (Or.inr ⟨p,hp,Or.inl ho⟩),
      (fun a => ∃ p, S p ∧ F.posThree a p),
      (fun a => ∃ p, S p ∧ F.two a p), ?_, ?_, ?_, ?_⟩
    · exact fun _ p hp up => ⟨p,hp,up⟩
    · rintro a q ⟨p,hp,up⟩ down
      exact step q (Or.inr ⟨p,hp,Or.inr (Or.inl ⟨a,up,down⟩)⟩)
    · exact fun _ p hp up => ⟨p,hp,up⟩
    · rintro a q ⟨p,hp,up⟩ down
      exact step q (Or.inr ⟨p,hp,Or.inr (Or.inr ⟨a,up,down⟩)⟩)

def ShortPath (F : Families V I) (Seed Terminal : V → Prop) : Prop :=
  ∃ p q, Seed p ∧ Terminal q ∧
    (p = q ∨ Edge F p q ∨ ∃ m, Edge F p m ∧ Edge F m q)

def LayerCut (F : Families V I) (Seed Terminal : V → Prop) : Prop :=
  ∃ S0 S1 S2 : V → Prop, (∀ p, Seed p → S0 p) ∧
    Rows F S0 S1 ∧ Rows F S1 S2 ∧ (∀ q, S2 q → Terminal q → False)

theorem short_iff (F : Families V I) (Seed Terminal : V → Prop) :
    ShortPath F Seed Terminal ↔
      ∃ q, Extend F (Extend F Seed) q ∧ Terminal q := by
  constructor
  · rintro ⟨p,q,hs,ht,path⟩
    refine ⟨q,?_,ht⟩
    rcases path with same | direct | ⟨m,first,second⟩
    · cases same
      exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr ⟨p,hs,direct⟩)
    · exact Or.inr ⟨m,Or.inr ⟨p,hs,first⟩,second⟩
  · rintro ⟨q,reach,ht⟩
    rcases reach with (hs | ⟨p,hs,e⟩) | ⟨m,(hm | ⟨p,hs,first⟩),second⟩
    · exact ⟨q,q,hs,ht,Or.inl rfl⟩
    · exact ⟨p,q,hs,ht,Or.inr (Or.inl e)⟩
    · exact ⟨m,q,hm,ht,Or.inr (Or.inl second)⟩
    · exact ⟨p,q,hs,ht,Or.inr (Or.inr ⟨m,first,second⟩)⟩

theorem no_short_path_iff_layer_cut (F : Families V I) (Seed Terminal : V → Prop) :
    (¬ ShortPath F Seed Terminal) ↔ LayerCut F Seed Terminal := by
  constructor
  · intro none
    refine ⟨Seed,Extend F Seed,Extend F (Extend F Seed),fun _ h => h,
      (rows_iff F _ _).2 (fun _ h => h),(rows_iff F _ _).2 (fun _ h => h),?_⟩
    exact fun q h ht => none ((short_iff F _ _).2 ⟨q,h,ht⟩)
  · rintro ⟨S0,S1,S2,start,r01,r12,avoid⟩ ⟨p,q,hs,ht,path⟩
    have one := (rows_iff F _ _).1 r01
    have two := (rows_iff F _ _).1 r12
    apply avoid q _ ht
    rcases path with same | direct | ⟨m,first,second⟩
    · cases same
      exact two p (Or.inl (one p (Or.inl (start p hs))))
    · exact two q (Or.inr ⟨p,one p (Or.inl (start p hs)),direct⟩)
    · exact two q (Or.inr ⟨m,one m (Or.inr ⟨p,start p hs,first⟩),second⟩)

#print axioms rows_iff
#print axioms short_iff
#print axioms no_short_path_iff_layer_cut
end E107.TwoStep
