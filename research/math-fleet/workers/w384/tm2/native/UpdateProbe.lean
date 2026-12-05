import Init
namespace Probe
namespace Function
variable {α : Sort u} {β : α → Sort v} [DecidableEq α]
def update (f : ∀ a, β a) (a' : α) (v : β a') (a : α) : β a :=
  if h : a = a' then Eq.ndrec v h.symm else f a


theorem update_self (a : α) (v : β a) (f : ∀ a, β a) : update f a v a = v :=
  dif_pos rfl


theorem update_of_ne {a a' : α} (h : a ≠ a') (v : β a') (f : ∀ a, β a) : update f a' v a = f a :=
  dif_neg h

end Function
variable {K A : Type} [DecidableEq K]
def family := fun z : Sum K Empty => List (Sum.elim (fun _ : K => A) (fun _ : Empty => A) z)
def outer (f : K → List A) : ∀ z : Sum K Empty, family (K:=K) (A:=A) z
  | .inl k => f k
  | .inr _ => []
example (s : K → List A) (v : A) (k : K) :
    Function.update (outer s) (.inl k) (v::s k) (.inl k) = v::s k := by
  exact Function.update_self
    (β := fun z : Sum K Empty => List (Sum.elim (fun _ : K => A) (fun _ : Empty => A) z)) _ _ _
example (s : K → List A) (v : A) (k j : K) (h : j ≠ k) :
    Function.update (outer s) (.inl k) (v::s k) (.inl j) = s j := by
  have hj : (Sum.inl j : Sum K Empty) ≠ Sum.inl k := fun he => h (Sum.inl.inj he)
  exact Function.update_of_ne
    (β := fun z : Sum K Empty => List (Sum.elim (fun _ : K => A) (fun _ : Empty => A) z)) hj _ _
example (x : List A) (h : List A = List A) : h.mpr x = x := by rfl
end Probe
