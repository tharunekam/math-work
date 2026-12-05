import PhantomSound
namespace Phantom167
structure Boundary where
  roots : List Nat
  num : Nat
  den : Nat
  low : Nat
  deriving DecidableEq

def segmentCheck (bs : List Boundary) : Cert → List Nat → Nat → Nat → Nat → Bool
  | .over, _, n, d, _ => decide (2*d ≤ n)
  | .tail, rs, n, d, l => tailOK rs n d l || decide (⟨rs,n,d,l⟩ ∈ bs)
  | .advance h ws t, rs, n, d, l => gap rs l h ws && segmentCheck bs t rs n d h
  | .choose t u, rs, n, d, l =>
      segmentCheck bs t (takeRoots rs l) (n*(l+1)) (d*l) (l+1) && segmentCheck bs u rs n d (l+1)

def Sealed (I : List Nat → Nat → Nat → Nat → Prop) (bs : List Boundary) : Prop :=
  ∀ s ∈ bs, ¬ I s.roots s.num s.den s.low

theorem sealed_nil {I} : Sealed I [] := by intro s h; cases h
theorem sealed_cons {I s bs} (h : ¬ I s.roots s.num s.den s.low) (t : Sealed I bs) :
    Sealed I (s::bs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hmem
  · exact h
  · exact t a hmem

theorem segment_sound {I} (m : Model I) {bs} (sealed : Sealed I bs) (c : Cert) :
    ∀ {rs n d l}, segmentCheck bs c rs n d l = true → ¬ I rs n d l := by
  induction c with
  | over =>
    intro rs n d l ok i
    exact m.over i (of_decide_eq_true ok)
  | tail =>
    intro rs n d l ok i
    simp only [segmentCheck, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with t | t
    · exact m.tail i t
    · exact sealed _ t i
  | advance h ws t ih =>
    intro rs n d l ok i
    simp only [segmentCheck, Bool.and_eq_true] at ok
    have hh : l ≤ h := by
      have hg := ok.1
      simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1.1
    rcases m.advance i hh with next | ⟨y,b,j,k,hp,hz,hl,hh,hk,pos,hb,he⟩
    · exact ih ok.2 next
    · exact gap_sound ok.1 hp hz hl hh hk pos hb he
  | choose t u ih1 ih2 =>
    intro rs n d l ok i
    simp only [segmentCheck, Bool.and_eq_true] at ok
    exact (m.step i).elim (ih1 ok.1) (ih2 ok.2)

end Phantom167
