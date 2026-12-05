import Init

/-! Focused diagnostic for the four dependent stack equalities in W384 Call. -/

namespace CallStackProbe

namespace Function

def update {ι : Type} {F : ι → Type} [DecidableEq ι] (s : ∀ i, F i) (i : ι) (v : F i) (j : ι) : F j :=
  if h : j = i then Eq.ndrec v h.symm else s j

theorem update_self {ι : Type} {F : ι → Type} [DecidableEq ι]
    (i : ι) (v : F i) (s : ∀ j, F j) : update s i v i = v := dif_pos rfl

theorem update_of_ne {ι : Type} {F : ι → Type} [DecidableEq ι] {i j : ι}
    (h : j ≠ i) (v : F i) (s : ∀ k, F k) : update s i v j = s j := dif_neg h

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


def callee (m : Machine) (slot : m.tm.K) (xs : List (m.tm.Γ slot)) (k : m.tm.K) :
    List (m.tm.Γ k) :=
  @dite (List (m.tm.Γ k)) (k = slot) (m.tm.eqK k slot)
    (fun h => by rw [h]; exact xs) (fun _ => [])

def combinedStack (m : Machine) (s : Store K A σ) (c : ∀ k, List (m.tm.Γ k)) :
    ∀ j, List (Alphabet (K := K) (A := A) m j)
  | .inl k => s.stk k
  | .inr (.inl _) => []
  | .inr (.inr k) => c k

theorem load_eq (m : Machine) (port : K) (s : Store K A σ)
    (xs : List (m.tm.Γ m.tm.k₀)) (j : K ⊕ Work m) :
    Transfer.data (base m (clear port s)) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) [] xs j =
      combinedStack m (clear port s) (callee m m.tm.k₀ xs) j := by
    unfold Transfer.data combinedStack base
    simp only [Function.update]
    cases j with
    | inl k => simp
    | inr w =>
      cases w with
      | inl u => cases u; simp
      | inr k =>
        by_cases h : k = m.tm.k₀
        · subst k
          simp [callee] <;> rfl
        · simp_all [callee]

theorem unload_eq (m : Machine) (port : K) (s : Store K A σ)
    (xs : List (m.tm.Γ m.tm.k₁)) (j : K ⊕ Work m) :
    Transfer.data (base m (clear port s)) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) xs [] j =
      combinedStack m (clear port s) (callee m m.tm.k₁ xs) j := by
    unfold Transfer.data combinedStack base
    simp only [Function.update]
    cases j with
    | inl k => simp
    | inr w =>
      cases w with
      | inl u => cases u; simp
      | inr k =>
        by_cases h : k = m.tm.k₁
        · subst k
          simp [callee] <;> rfl
        · simp_all [callee]

end CallStackProbe
