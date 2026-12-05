import Init

/-! Focused diagnostic for the four dependent stack equalities in W384 Call. -/

namespace CallStackProbe

namespace Function

def update {ι : Type} {F : ι → Type} [DecidableEq ι] (s : ∀ i, F i) (i : ι) (v : F i) (j : ι) : F j :=
  if h : j = i then Eq.ndrec v h.symm else s j

end Function

namespace Transfer

def data {J : Type} {Δ : J → Type} [DecidableEq J] (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys : List (Δ dst)) : ∀ j, List (Δ j) :=
  Function.update (Function.update base src xs) dst ys

end Transfer

structure SubMachine where
  K : Type
  Γ : K → Type
  eqK : DecidableEq K
  k₀ : K
  k₁ : K

instance (m : SubMachine) : DecidableEq m.K := m.eqK

structure Machine where
  tm : SubMachine

structure Store (K A σ : Type) where
  state : σ
  stk : K → List A

variable {K A σ : Type} [DecidableEq K]

abbrev Work (m : Machine) := Unit ⊕ m.tm.K
abbrev Alphabet (m : Machine) : K ⊕ Work m → Type :=
  Sum.elim (fun _ => A) (Sum.elim (fun _ => A) m.tm.Γ)

def base (m : Machine) (s : Store K A σ) : ∀ j, List (Alphabet (K := K) (A := A) m j)
  | .inl k => s.stk k
  | .inr _ => []

def clear (port : K) (s : Store K A σ) : Store K A σ :=
  ⟨s.state, Function.update s.stk port []⟩

theorem entry_eq (m : Machine) (port : K) (s : Store K A σ) (j : K ⊕ Work m) :
    base m s j =
      Transfer.data (base m s) (.inl port) (.inr (.inl ())) (s.stk port) [] j := by
  unfold Transfer.data
  unfold base
  simp only [Function.update]
  cases j with
  | inl k =>
    by_cases h : k = port
    · subst k; simp <;> rfl
    · simp_all
  | inr w =>
    cases w with
    | inl u => cases u; simp
    | inr k => simp

theorem input_join (m : Machine) (port : K) (s : Store K A σ) (xs : List A) (j : K ⊕ Work m) :
    Transfer.data (base m s) (.inl port) (.inr (.inl ())) [] xs j =
      Transfer.data (base m (clear port s)) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) xs [] j := by
  unfold Transfer.data clear
  unfold base
  simp only [Function.update]
  cases j with
  | inl k =>
    by_cases h : k = port
    · subst k; simp <;> rfl
    · simp_all
  | inr w =>
    cases w with
    | inl u => cases u; simp
    | inr k =>
      by_cases h : k = m.tm.k₀
      · subst k; simp <;> rfl
      · simp_all

theorem output_join (m : Machine) (port : K) (s : Store K A σ) (xs : List A) (j : K ⊕ Work m) :
    Transfer.data (base m (clear port s)) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) [] xs j =
      Transfer.data (base m (clear port s)) (.inr (.inl ())) (.inl port) xs [] j := by
  unfold Transfer.data clear
  unfold base
  simp only [Function.update]
  cases j with
  | inl k =>
    by_cases h : k = port
    · subst k; simp <;> rfl
    · simp_all
  | inr w =>
    cases w with
    | inl u => cases u; simp
    | inr k =>
      by_cases h : k = m.tm.k₁
      · subst k; simp <;> rfl
      · simp_all

theorem return_eq (m : Machine) (port : K) (s : Store K A σ) (ys : List A) (j : K ⊕ Work m) :
    Transfer.data (base m (clear port s)) (.inr (.inl ())) (.inl port) [] ys j =
      base m ⟨s.state, Function.update s.stk port ys⟩ j := by
  unfold Transfer.data clear
  unfold base
  simp only [Function.update]
  cases j with
  | inl k =>
    by_cases h : k = port
    · subst k; simp <;> rfl
    · simp_all
  | inr w =>
    cases w with
    | inl u => cases u; simp
    | inr k => simp

end CallStackProbe
