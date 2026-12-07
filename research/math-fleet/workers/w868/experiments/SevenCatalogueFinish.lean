module
prelude
public import W868Draft.SevenCatalogueStep

@[expose] public section
namespace W868.SevenFamily

def Four (R : Relation 7) : Prop :=
  ∃ a b c d : V, R a b = true ∧ R a c = true ∧ R a d = true ∧
    R b c = true ∧ R b d = true ∧ R c d = true

def Outcome (R : Relation 7) : Prop := Four R ∨ HasFamily (fun u v => R u v = true)

theorem transport {A B : Relation 7} (ref : Represents A B) (result : Outcome A) : Outcome B := by
  obtain ⟨p,onto,adj⟩ := ref
  rcases result with h | h
  · obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := h
    exact Or.inl ⟨p a,p b,p c,p d,(adj _ _).trans ab,(adj _ _).trans ac,(adj _ _).trans ad,
      (adj _ _).trans bc,(adj _ _).trans bd,(adj _ _).trans cd⟩
  · let g (x : V) := Classical.choose (onto x)
    have right (x : V) : p (g x)=x := Classical.choose_spec (onto x)
    obtain ⟨f,proper,rule⟩ := h
    refine Or.inr ⟨fun k x => f k (g x),?_,?_⟩
    · intro k x y xy
      apply proper
      rw [←adj,right,right]
      exact xy
    · intro s safe
      obtain ⟨t,mask⟩ := pack_bits (fun i => s.val.testBit (p i).val)
      have inside (i : V) : contains t i ↔ contains s (p i) := by
        unfold contains
        rw [mask]
      have safe' : TriangleFreeOn (fun i j => A i j=true) t := by
        intro i j k mi mj mk ij ik jk
        exact safe (p i) (p j) (p k) ((inside i).mp mi) ((inside j).mp mj) ((inside k).mp mk)
          ((adj _ _).trans ij) ((adj _ _).trans ik) ((adj _ _).trans jk)
      obtain ⟨a,b,ok⟩ := rule t safe'
      refine ⟨a,b,?_⟩
      intro k ha hb
      obtain ⟨c,off⟩ := ok k ha hb
      refine ⟨c,?_⟩
      intro x hx
      apply off (g x) ((inside _).mpr ?_)
      simpa only [right] using hx

def vertexColour (w : Nat) (v : V) : Colour :=
  ⟨((w >>> (2*v.val+2)) % 4),Nat.mod_lt _ (by decide)⟩

def EasyOK (hard : List Nat) (E w : Nat) : Prop :=
  if w % 4 = 0 then
    let a := slot w 2
    let b := slot w 5
    let c := slot w 8
    let d := slot w 11
    bits E a b = true ∧ bits E a c = true ∧ bits E a d = true ∧
      bits E b c = true ∧ bits E b d = true ∧ bits E c d = true
  else if w % 4 = 1 then
    (∀ v, vertexColour w v ≠ 3) ∧
    (∀ i j : V, bits E i j = true → vertexColour w i ≠ vertexColour w j)
  else E ∈ hard

instance (hard : List Nat) (E w : Nat) : Decidable (EasyOK hard E w) := by
  unfold EasyOK
  split <;> infer_instance

theorem checked_outcome (hard : List Nat) {E w : Nat}
    (cases : ∀ F ∈ hard, HasFamily (fun i j => adjacent F i j = true))
    (ok : EasyOK hard E w) : Outcome (bits E) := by
  unfold EasyOK at ok
  split at ok
  · exact Or.inl ⟨_,_,_,_,ok⟩
  · split at ok
    · refine Or.inr ⟨fun _ => vertexColour w,fun _ => ok.2,?_⟩
      exact fun _ _ => ⟨0,0,fun _ _ _ => ⟨3,fun v _ => ok.1 v⟩⟩
    · exact Or.inr (cases E ok)

theorem catalogue_complete {count : Nat} {table : Fin count → Nat}
    (classes : Covers 7 count table) (ends : ∀ k, Outcome (bits (table k))) (R : Relation 7)
    (diag : ∀ i, R i i = false) (sym : ∀ i j, R i j = R j i) (free : ¬Four R) :
    HasFamily (fun i j => R i j = true) := by
  obtain ⟨k,ref⟩ := classes R diag sym
  exact (transport ref (ends k)).resolve_left free

end W868.SevenFamily

#print axioms W868.SevenFamily.transport
#print axioms W868.SevenFamily.checked_outcome
#print axioms W868.SevenFamily.catalogue_complete
