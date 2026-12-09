import CoreRegisteredH2
import TwoStepLayers

local notation "ℕ" => Nat
namespace E107.TwoStep.Registered

def BoundedH2 : Prop :=
  let I := Fin 15
  let E := I × I
  ∀ h : I → I → I → Bool,
  let C (s : Bool) (n : ℕ) (a : I) (p : E) := ∃ f : ℕ → I,
    f 0 = a ∧ f (n-2) = p.1 ∧ f (n-1) = p.2 ∧
    (∀ i, i+1 < n → f i < f (i+1)) ∧ ∀ i, i+2 < n → h (f i) (f (i+1)) (f (i+2)) = s
  let K := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let M (n m : ℕ) := ∀ a p q, C true n a p → C false m a q → p.2 ≠ q.2
  let L (p q : E) :=
    (∃ a b c, a < b ∧ b < c ∧
      if h a b c then (p=(b,c) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(a,b))
      else (p=(a,b) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(b,c))) ∨
    (∃ a, C true 3 a p ∧ C false 3 a q) ∨ (∃ a, C true 2 a p ∧ C false 4 a q)
  K → h 6 7 8=true → h 6 7 9=true → h 6 8 9=false → h 7 8 9=false →
  (¬ ∃ a p, C true 5 a p) → (¬ ∃ a p, C false 6 a p) → M 4 4 → M 3 5 →
  (∃ a p, C false 5 a p) →
  ∃ a b p q, C false 5 a p ∧ (p = q ∨ L p q ∨ ∃ m, L p m ∧ L m q) ∧ C true 4 b q

def ExcludeLayerCuts : Prop :=
  let I := Fin 15
  let E := I × I
  ∀ h : I → I → I → Bool,
  let C (s : Bool) (n : ℕ) (a : I) (p : E) := ∃ f : ℕ → I,
    f 0 = a ∧ f (n-2) = p.1 ∧ f (n-1) = p.2 ∧
    (∀ i, i+1 < n → f i < f (i+1)) ∧ ∀ i, i+2 < n → h (f i) (f (i+1)) (f (i+2)) = s
  let K := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let M (n m : ℕ) := ∀ a p q, C true n a p → C false m a q → p.2 ≠ q.2
  let F : E107.TwoStep.Families E I :=
    ⟨(fun p q => ∃ a b c, a < b ∧ b < c ∧
      if h a b c then (p=(b,c) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(a,b))
      else (p=(a,b) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(b,c))), C true 3, C false 3, C true 2, C false 4⟩
  K → h 6 7 8=true → h 6 7 9=true → h 6 8 9=false → h 7 8 9=false →
  (¬ ∃ a p, C true 5 a p) → (¬ ∃ a p, C false 6 a p) → M 4 4 → M 3 5 →
  (∃ a p, C false 5 a p) →
  ¬ E107.TwoStep.LayerCut F (fun p => ∃ a, C false 5 a p) (fun q => ∃ b, C true 4 b q)

private theorem short_of_no_cut {V I : Type} {F : Families V I} {S T : V → Prop}
    (exclude : ¬ LayerCut F S T) : ShortPath F S T :=
  Classical.byContradiction fun none => exclude ((no_short_path_iff_layer_cut F S T).1 none)

theorem bounded_of_exclusion (cert : ExcludeLayerCuts) : BoundedH2 := by
  intro tab C K M L packet c0 c1 c2 c3 pos neg sep44 sep35 seed
  obtain ⟨p,q,⟨a,hs⟩,⟨b,ht⟩,edges⟩ :=
    short_of_no_cut (cert tab packet c0 c1 c2 c3 pos neg sep44 sep35 seed)
  exact ⟨a,b,p,q,hs,edges,ht⟩

theorem registered_of_bounded (cert : BoundedH2) : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro tab C K M L packet c0 c1 c2 c3 pos neg sep44 sep35 seed
  obtain ⟨a,b,p,q,hs,edges,ht⟩ := cert tab packet c0 c1 c2 c3 pos neg sep44 sep35 seed
  refine ⟨a,b,p,q,hs,?_,ht⟩
  rcases edges with same | direct | ⟨m,first,second⟩
  · cases same
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl direct
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl first) second

theorem registered_of_layer_exclusion (cert : ExcludeLayerCuts) : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  registered_of_bounded (bounded_of_exclusion cert)

#print axioms bounded_of_exclusion
#print axioms registered_of_bounded
#print axioms registered_of_layer_exclusion
end E107.TwoStep.Registered
