module
prelude
public import RecurrentPairPatterns

@[expose] public section
namespace Erdos41.PairTranslateLimits
open ListTripleBridge CrossPairProgressions RecurrentPairPatterns

def Direct (P Q : Nat → Prop) : Prop :=
  ∀a b s t,P a → P b → Q s → Q t → a+s=b+t → a=b

def LocalLimit (P Q : Nat → Prop) (t : Nat → Nat) : Prop :=
  ∀s,∃n,∀i,n≤i → (InTwo P (t i+s) ↔ Q s)

private def Edge (P Q : Nat → Prop) : Prop :=
  ∃s₀ s₁ f e,Q s₀ ∧ Q s₁ ∧ P f ∧ P e ∧ f≠e ∧ s₀+e=s₁+f

private theorem direct_of_no_edge {P Q : Nat → Prop} (no : ¬Edge P Q) :
    Direct P Q := by
  intro a b s t ha hb hs ht eq
  rcases Classical.em (a=b) with yes|different
  · exact yes
  · exact False.elim (no ⟨s,t,b,a,hs,ht,hb,ha,Ne.symm different,by omega⟩)

/-- All limits of the translated pair-sum predicate, on natural offsets.
An intersecting old gap forces exact equality to one translate of the
sites, with eventual anchors on the converging shifts. -/
theorem classify {P Q : Nat → Prop} (B : Unique P) (t : Nat → Nat)
    (inj : ∀i j,t i=t j → i=j) (stable : LocalLimit P Q t) :
    Direct P Q ∨ ∃s₀ f,
      (∀s,Q s ↔ ∃w,P w ∧ w+s₀=f+s) ∧
      ∃n,∀i,n≤i → ∃z,P z ∧ z+f=t i+s₀ := by
  rcases Classical.em (Edge P Q) with yes|no
  · obtain ⟨s₀,s₁,f,e,q₀,q₁,hf,he,ne,gap⟩ := yes
    obtain ⟨n₀,l₀⟩ := stable s₀
    obtain ⟨n₁,l₁⟩ := stable s₁
    let n := n₀+n₁
    have bound₀ : n₀≤n := by dsimp only [n]; omega
    have bound₁ : n₁≤n := by dsimp only [n]; omega
    have anchors (i : Nat) (hi : n≤i) : ∃z,P z ∧ z+f=t i+s₀ := by
      have left := (l₀ i (Nat.le_trans bound₀ hi)).mpr q₀
      have right := (l₁ i (Nat.le_trans bound₁ hi)).mpr q₁
      obtain ⟨z,hz,eq,_⟩ := shared B left right hf he ne (by omega)
      exact ⟨z,hz,eq⟩
    refine Or.inr ⟨s₀,f,?_,n,anchors⟩
    intro s
    obtain ⟨k,lk⟩ := stable s
    let m := n+k
    have mn : n≤m := by dsimp only [m]; omega
    have mk : k≤m := by dsimp only [m]; omega
    obtain ⟨z,hz,az⟩ := anchors m mn
    constructor
    · intro hs
      obtain ⟨z',hz',az'⟩ := anchors (m+1) (by omega)
      have shifts : t m≠t (m+1) := by
        intro eq
        have eqm := inj m (m+1) eq
        omega
      have distinct : z≠z' := by omega
      have left := (lk m mk).mpr hs
      have right := (lk (m+1) (by omega)).mpr hs
      obtain ⟨w,hw,ww,_⟩ := shared B left right hz hz' distinct (by omega)
      exact ⟨w,hw,by omega⟩
    · rintro ⟨w,hw,ww⟩
      apply (lk m mk).mp
      exact ⟨w,z,hw,hz,by omega⟩
  · exact Or.inl (direct_of_no_edge no)

end Erdos41.PairTranslateLimits
#print axioms Erdos41.PairTranslateLimits.classify
