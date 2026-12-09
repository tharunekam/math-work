prelude
import FiniteControlAction
import Init.Data.List.Lemmas

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

def readLow (f : Observation) : Observation := fun x => f (prepend false x)
def readDiff (f : Observation) : Observation := fun x => f (prepend false x) ⊻ f (prepend true x)

def basisExpansion : Nat → Observation → List Support
  | 0,f => if f (fun _ => false) then [[]] else []
  | w+1,f => ((basisExpansion w (readLow f)).map (List.cons false)) ++
      ((basisExpansion w (readDiff f)).map (List.cons true))

def Local (w : Nat) (f : Observation) : Prop := ∀ x y, pack w x=pack w y → f x=f y

private theorem local_slice (w : Nat) (f : Observation) (hf : Local (w+1) f) (b : Bool) :
    Local w (fun x => f (prepend b x)) := by
  intro x y h
  exact hf _ _ (congrArg (fun z => (z,b)) h)

private theorem factor (b a c : Bool) : (b && a) ⊻ (b && c) = (b && (a ⊻ c)) := by
  cases b <;> cases a <;> cases c <;> rfl

private theorem prepend_masks (b : Bool) (ms : List Support) (x : Input) :
    valueList (ms.map (List.cons b)) x = (((!b)||x 0) && valueList ms (tail x)) := by
  induction ms with
  | nil => change false=(_ && false); cases ((!b)||x 0) <;> rfl
  | cons m ms ih =>
    change (((!b || x 0) && value m (tail x)) ⊻ valueList (ms.map _) x) = _
    rw [ih]
    exact factor _ _ _

private theorem reconstruct (b a c : Bool) : a ⊻ (b && (a ⊻ c)) = (if b then c else a) := by
  cases b <;> cases a <;> cases c <;> rfl

theorem expansion_value : ∀ w f, Local w f → ∀ x, valueList (basisExpansion w f) x = f x
  | 0,f,h,x => by
    have eq := h (fun _ => false) x rfl
    cases hv : f (fun _ => false) <;> simp [basisExpansion,hv,valueList,value] at * <;> assumption
  | w+1,f,h,x => by
    have hlow := local_slice w f h false
    have hhigh := local_slice w f h true
    have hd : Local w (readDiff f) := fun a b hh =>
      by
        change (f (prepend false a) ⊻ f (prepend true a)) = _
        have h0 : f (prepend false a)=f (prepend false b) := hlow a b hh
        have h1 : f (prepend true a)=f (prepend true b) := hhigh a b hh
        rw [h0,h1]
        rfl
    rw [basisExpansion,list_append,prepend_masks,prepend_masks,
      expansion_value w (readLow f) hlow,expansion_value w (readDiff f) hd]
    change (f (prepend false (tail x)) ⊻ (x 0 && (f (prepend false (tail x)) ⊻ f (prepend true (tail x))))) = f x
    rw [reconstruct]
    have eq : prepend (x 0) (tail x)=x := by funext i; cases i <;> rfl
    cases hx : x 0 <;> simp_all

/-- Any squarefree monomial actually emitted by the physical truth-table
expansion has its correctly measured coefficient equal to one. -/
theorem expansion_member : ∀ w f m, m ∈ basisExpansion w f → m.length=w ∧ readANF m f=true
  | 0,f,m,h => by
    cases hv : f (fun _ => false) with
    | false => simp [basisExpansion,hv] at h
    | true =>
      simp only [basisExpansion,hv,if_true] at h
      cases h with
      | head => exact ⟨rfl,hv⟩
      | tail _ hh => cases hh
  | w+1,f,m,h => by
    have peel : ∀ (ls rs : List Support), m ∈ ls.map (List.cons false) ++ rs.map (List.cons true) →
      (∃ s, s ∈ ls ∧ m=false::s) ∨ (∃ s, s ∈ rs ∧ m=true::s) := by
      intro ls rs hh
      rcases List.mem_append.mp hh with hh|hh
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
        exact Or.inl ⟨s,hs,rfl⟩
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
        exact Or.inr ⟨s,hs,rfl⟩
    rcases peel _ _ h with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · have hz := expansion_member w (readLow f) s hs
      exact ⟨congrArg (·+1) hz.1,hz.2⟩
    · have hz := expansion_member w (readDiff f) s hs
      exact ⟨congrArg (·+1) hz.1,hz.2⟩

theorem legal_expansion (w : Nat) (f : Observation) (hf : Local w f)
    (vanish : ∀ m, m.length=w → readANF m f=true → legal m) :
    ∃ ms : List Support, law w ms ∧ valueList ms=f := by
  refine ⟨basisExpansion w f,?_,funext (expansion_value w f hf)⟩
  intro m hm
  obtain ⟨hl,hc⟩ := expansion_member w f m hm
  exact ⟨hl,vanish m hl hc⟩

#print axioms expansion_value
#print axioms expansion_member
#print axioms legal_expansion

end Rule30Control
