import Init

namespace E19TipPair

def meet {V : Type} (p q : V × V) : Prop :=
  p.1=q.1 ∨ p.1=q.2 ∨ p.2=q.1 ∨ p.2=q.2

def samePair {V : Type} (p q : V × V) : Prop :=
  (p.1=q.1 ∧ p.2=q.2) ∨ (p.1=q.2 ∧ p.2=q.1)

/-- The sum of injective tip labels distinguishes two distinct unordered
pairs whenever they share a point. Only left cancellation and commutativity
are used, so the lemma applies to sums in arbitrary abelian groups. -/
theorem overlapping_equal {V C : Type} (label : V → C)
    (injective : ∀ a b, label a=label b → a=b) (add : C → C → C)
    (comm : ∀ x y, add x y=add y x)
    (cancel : ∀ x y z, add x y=add x z → y=z)
    (p q : V × V) (contact : meet p q)
    (colors : add (label p.1) (label p.2) = add (label q.1) (label q.2)) :
    samePair p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  change a=c ∨ a=d ∨ b=c ∨ b=d at contact
  change add (label a) (label b)=add (label c) (label d) at colors
  change (a=c ∧ b=d) ∨ (a=d ∧ b=c)
  rcases contact with h|h|h|h
  · subst c
    exact Or.inl ⟨rfl,injective _ _ (cancel _ _ _ colors)⟩
  · subst d
    exact Or.inr ⟨rfl,injective _ _ (cancel _ _ _ (colors.trans (comm _ _)))⟩
  · subst c
    exact Or.inr ⟨injective _ _ (cancel _ _ _ ((comm _ _).trans colors)),rfl⟩
  · subst d
    exact Or.inl ⟨injective _ _ (cancel _ _ _ ((comm _ _).trans (colors.trans (comm _ _)))),rfl⟩

/-- Every block is represented by its two tips. Distinct hub blocks have
distinct tip sums; every other intersection occurs at a tip. -/
theorem coloring {B V C : Type} (tips : B → V × V) (hub : B → Prop)
    (intersects : B → B → Prop) (label : V → C)
    (injective : ∀ a b, label a=label b → a=b) (add : C → C → C)
    (comm : ∀ x y, add x y=add y x)
    (cancel : ∀ x y z, add x y=add x z → y=z)
    (faithful : ∀ b c, samePair (tips b) (tips c) → b=c)
    (intersection : ∀ b c, intersects b c → meet (tips b) (tips c) ∨ (hub b ∧ hub c))
    (centers : ∀ b c, b≠c → hub b → hub c →
      add (label (tips b).1) (label (tips b).2) ≠ add (label (tips c).1) (label (tips c).2)) :
    ∃ col : B → C, ∀ b c, b≠c → intersects b c → col b≠col c := by
  refine ⟨fun b => add (label (tips b).1) (label (tips b).2),?_⟩
  intro b c different hit equal
  rcases intersection b c hit with tipsMeet|⟨hb,hc⟩
  · exact different (faithful b c (overlapping_equal label injective add comm cancel _ _ tipsMeet equal))
  · exact centers b c different hb hc equal

def evenTip (i : Fin 6) : Fin 13 := ⟨2*i.val,by omega⟩
def oddTip (i : Fin 6) : Fin 13 := ⟨2*i.val+1,by omega⟩

theorem thirteen_comm : ∀ x y : Fin 13,x+y=y+x := by decide +kernel
theorem thirteen_cancel : ∀ x y z : Fin 13,x+y=x+z → y=z := by decide +kernel

/-- The six canonical spokes have pairwise distinct center-conflict colors. -/
theorem center_sums : ∀ i j : Fin 6, evenTip i+oddTip i=evenTip j+oddTip j → i=j := by
  decide +kernel

end E19TipPair
#print axioms E19TipPair.overlapping_equal
#print axioms E19TipPair.coloring
#print axioms E19TipPair.thirteen_cancel
#print axioms E19TipPair.center_sums
