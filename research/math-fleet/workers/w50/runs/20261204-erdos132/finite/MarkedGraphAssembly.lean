import Init

namespace Erdos132.MarkedGraphAssembly

/-- Each two marked edges have one pair of compatible cross edges. -/
def Rectangle {V : Type} (e : V → V → Prop) : Prop :=
  ∀ a b c d, e a b → e c d → (e a c ∧ e b d) ∨ (e a d ∧ e b c)

def TriangleFree {V : Type} (e : V → V → Prop) : Prop :=
  ∀ a b c, e a b → e a c → e b c → False

/-- The bipartition is given explicitly by the two neighbourhoods of
one marked edge, with all vertices outside their union isolated. -/
theorem factor {V : Type} {e : V → V → Prop} 
    (tri : TriangleFree e) (rect : Rectangle e) {a b : V} (edge : e a b) :
    (∀ i, ¬ (e i a ∧ e i b)) ∧
    (∀ i j, e i j ↔ ((e i a ∧ e j b) ∨ (e i b ∧ e j a))) := by
  have apart (i : V) : ¬(e i a ∧ e i b) :=
    fun h => tri i a b h.1 h.2 edge
  refine ⟨apart,?_⟩
  intro i j
  constructor
  · intro hij
    exact rect i j a b hij edge
  · intro h
    cases h with
    | inl old =>
      cases rect i a j b old.1 old.2 with
      | inl target => exact target.1
      | inr clash => exact False.elim (apart i ⟨old.1,clash.1⟩)
    | inr old =>
      cases rect i b j a old.1 old.2 with
      | inl target => exact target.1
      | inr clash => exact False.elim (apart i ⟨clash.1,old.1⟩)

def pairCover {V : Type} (S : V → Prop) : Prop :=
  ∃ a b, ∀ i, S i → i=a ∨ i=b

def singletonCover {V : Type} (S : V → Prop) : Prop :=
  ∃ a, ∀ i, S i → i=a

private theorem pair_of_no_three {V : Type} (S : V → Prop) (a : V) (ha : S a)
    (test : ∀ i j k, S i → S j → S k → i≠j → i≠k → j≠k → False) :
    pairCover S := by
  classical
  cases Classical.em (∃ b, S b ∧ b≠a) with
  | inr one =>
    refine ⟨a,a,fun i hi => Or.inl ?_⟩
    exact Classical.byContradiction (fun ne => one ⟨i,hi,ne⟩)
  | inl two =>
    obtain ⟨b,hb,ne⟩ := two
    refine ⟨a,b,?_⟩
    intro i hi
    cases Classical.em (i=a) with
    | inl h => exact Or.inl h
    | inr h =>
      apply Or.inr
      exact Classical.byContradiction (fun ib => test a b i ha hb hi (fun eq => ne eq.symm)
        (fun eq => h eq.symm) (fun eq => ib eq.symm))

/-- If a complete bipartite graph has no two-by-three rectangle, its
nontrivial component is a star or has at most two vertices on each side. -/
theorem sizes {V : Type} (X Y : V → Prop) {a b : V} (xa : X a) (yb : Y b)
    (no23 : ∀ a b c d f, X a → X b → Y c → Y d → Y f →
      a≠b → c≠d → c≠f → d≠f → False)
    (no32 : ∀ a b c d f, Y a → Y b → X c → X d → X f →
      a≠b → c≠d → c≠f → d≠f → False) :
    singletonCover X ∨ singletonCover Y ∨ (pairCover X ∧ pairCover Y) := by
  classical
  cases Classical.em (∃ a', X a' ∧ a'≠a) with
  | inr h =>
    exact Or.inl ⟨a,fun i hi => Classical.byContradiction (fun ne => h ⟨i,hi,ne⟩)⟩
  | inl h =>
    obtain ⟨a',ha,na⟩ := h
    cases Classical.em (∃ b', Y b' ∧ b'≠b) with
    | inr h =>
      exact Or.inr (Or.inl ⟨b,fun i hi => Classical.byContradiction (fun ne => h ⟨i,hi,ne⟩)⟩)
    | inl h =>
      obtain ⟨b',hb,nb⟩ := h
      exact Or.inr (Or.inr ⟨pair_of_no_three X a xa (fun i j k hi hj hk =>
          no32 b' b i j k hb yb hi hj hk nb),
        pair_of_no_three Y b yb (fun i j k hi hj hk => no23 a' a i j k ha xa hi hj hk na)⟩)

end Erdos132.MarkedGraphAssembly
#print axioms Erdos132.MarkedGraphAssembly.factor
#print axioms Erdos132.MarkedGraphAssembly.sizes
