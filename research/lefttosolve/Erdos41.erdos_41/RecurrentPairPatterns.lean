module
prelude
public import CrossPairProgressions

@[expose] public section
namespace Erdos41.RecurrentPairPatterns
open ListTripleBridge CrossPairProgressions

def Occurs (P S : Nat → Prop) (t : Nat) : Prop :=
  ∀s,S s → InTwo P (t+s)

private theorem supported {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀w∈[a,b,c], P w := by
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> assumption

/-- Pair sums separated by a genuine nonzero site gap share one site.
The other two representatives are forced to be the ends of that gap. -/
theorem shared {P : Nat → Prop} (B : Unique P) {p q a b : Nat}
    (pa : InTwo P p) (qa : InTwo P q) (ha : P a) (hb : P b) (ne : a≠b)
    (eq : p+b=q+a) : ∃z,P z ∧ z+a=p ∧ z+b=q := by
  obtain ⟨u,v,hu,hv,sum⟩ := pa
  obtain ⟨x,y,hx,hy,other⟩ := qa
  have perm := B [u,v,b] [x,y,a] (supported hu hv hb) (supported hx hy ha)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have h := perm.mem_iff.mpr (show a∈[x,y,a] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · exact ⟨v,hv,by omega,by omega⟩
  · exact ⟨u,hu,by omega,by omega⟩
  · exact False.elim (ne h)

/-- A nonzero old site gap inside a pattern forces each occurrence to
have a site anchor, including when the pattern contains infinitely many
offsets. Positive and negative translates can be encoded by a common
translation of the natural coordinates. -/
theorem anchor {P S : Nat → Prop} (B : Unique P) {s₀ s₁ f e t : Nat}
    (p₀ : S s₀) (p₁ : S s₁) (hf : P f) (he : P e) (ne : f≠e)
    (gap : s₀+e=s₁+f) (present : Occurs P S t) :
    ∃z,P z ∧ z+f=t+s₀ := by
  obtain ⟨z,hz,eq,_⟩ := shared B (present _ p₀) (present _ p₁) hf he ne (by omega)
  exact ⟨z,hz,eq⟩

/-- Exactly two distinct occurrences suffice. Every single offset must
then be a site with the same translation, and the entire occurrence set
is exactly the complementary translate of the original site set. -/
theorem classify {P S : Nat → Prop} (B : Unique P) {s₀ s₁ f e t t' : Nat}
    (p₀ : S s₀) (p₁ : S s₁) (hf : P f) (he : P e) (ne : f≠e)
    (gap : s₀+e=s₁+f) (different : t≠t') (first : Occurs P S t)
    (second : Occurs P S t') :
    (∀s,S s → ∃w,P w ∧ w+s₀=f+s) ∧
    (∀v,Occurs P S v ↔ ∃z,P z ∧ z+f=v+s₀) := by
  obtain ⟨z,hz,az⟩ := anchor B p₀ p₁ hf he ne gap first
  obtain ⟨z',hz',az'⟩ := anchor B p₀ p₁ hf he ne gap second
  have distinct : z≠z' := by omega
  have core (s : Nat) (hs : S s) : ∃w,P w ∧ w+s₀=f+s := by
    obtain ⟨w,hw,ww,_⟩ := shared B (first _ hs) (second _ hs) hz hz' distinct (by omega)
    exact ⟨w,hw,by omega⟩
  refine ⟨core,?_⟩
  intro v
  constructor
  · exact anchor B p₀ p₁ hf he ne gap
  · rintro ⟨a,ha,eq⟩ s hs
    obtain ⟨w,hw,ww⟩ := core s hs
    exact ⟨w,a,hw,ha,by omega⟩

/-- A fixed extra offset outside the expected old-site translate can
occur at at most one site anchor. This counts transient windows as well
as recurrent ones. -/
theorem one_extra {P : Nat → Prop} (B : Unique P) {s₀ f s t t' z z' : Nat}
    (hz : P z) (hz' : P z') (az : z+f=t+s₀) (az' : z'+f=t'+s₀)
    (first : InTwo P (t+s)) (second : InTwo P (t'+s))
    (missing : ¬∃w,P w ∧ w+s₀=f+s) : t=t' := by
  rcases Classical.em (t=t') with done|different
  · exact done
  · have distinct : z≠z' := by omega
    obtain ⟨w,hw,ww,_⟩ := shared B first second hz hz' distinct (by omega)
    exact False.elim (missing ⟨w,hw,by omega⟩)

end Erdos41.RecurrentPairPatterns
#print axioms Erdos41.RecurrentPairPatterns.shared
#print axioms Erdos41.RecurrentPairPatterns.anchor
#print axioms Erdos41.RecurrentPairPatterns.classify
#print axioms Erdos41.RecurrentPairPatterns.one_extra
