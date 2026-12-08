prelude
import Init.Data.List.Find
import Init.Omega

namespace Support26407ForestChildren

/-- Choose one outside divisor of the successor, whenever one exists. -/
def child (outside : List Nat) (p : Nat) : Option Nat :=
  outside.find? (fun q => decide (q ∣ p+1))

theorem leaf_iff (outside : List Nat) (p : Nat) :
    child outside p = none ↔ ∀ q ∈ outside, ¬q ∣ p+1 := by
  simp [child, List.find?_eq_none]

theorem member {outside : List Nat} {p q : Nat} (chosen : child outside p = some q) : q ∈ outside :=
  List.mem_of_find?_eq_some chosen

theorem divides {outside : List Nat} {p q : Nat} (chosen : child outside p = some q) : q ∣ p+1 :=
  of_decide_eq_true (List.find?_some (p := fun t : Nat => decide (t ∣ p+1)) chosen)

theorem injective {outside : List Nat} {p r q : Nat} (hp : p ∈ outside) (hr : r ∈ outside)
    (unique : ∀ t ∈ outside, ∀ a ∈ outside, ∀ b ∈ outside, t ∣ a+1 → t ∣ b+1 → a=b)
    (left : child outside p = some q) (right : child outside r = some q) : p = r :=
  unique q (member left) p hp r hr (divides left) (divides right)

/-- Every selected outside edge is an actual arithmetic supplier step.
Since both endpoints are odd and exceed one, its multiplier is at least two. -/
theorem multiplier {outside : List Nat} {p q : Nat} (hp : p ∈ outside)
    (odd : ∀ t ∈ outside, t%2=1) (large : ∀ t ∈ outside, 1<t)
    (chosen : child outside p = some q) : q < p ∧ ∃ k, 2 ≤ k ∧ p=k*q-1 := by
  obtain ⟨k, hk⟩ := divides chosen
  have qp := member chosen
  have oq := odd q qp
  have op := odd p hp
  have big := large q qp
  have two : 2 ≤ k := by
    by_cases z : k=0
    · subst k
      simp at hk
    by_cases one : k=1
    · subst k
      simp only [Nat.mul_one] at hk
      omega
    omega
  have bound := Nat.mul_le_mul_left q two
  have eq : p+1=k*q := hk.trans (Nat.mul_comm _ _)
  constructor
  · omega
  · exact ⟨k,two,by omega⟩

#print axioms leaf_iff
#print axioms injective
#print axioms multiplier
end Support26407ForestChildren
