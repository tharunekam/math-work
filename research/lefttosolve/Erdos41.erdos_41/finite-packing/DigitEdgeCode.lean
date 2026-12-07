module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.DigitEdgeCode

abbrev Edge := Nat × Nat

def OrderUnique (h : Nat) (P : Nat → Prop) : Prop :=
  ∀ u v : List Nat, (∀a∈u, P a) → (∀a∈v, P a) →
    u.length=h → v.length=h → u.sum=v.sum → u.Perm v

def code (M : Nat) (e : Edge) := e.1+M*e.2

def CodedUnique (h M : Nat) (E : Edge → Prop) : Prop :=
  ∀ u v : List Edge, (∀e∈u, E e) → (∀e∈v, E e) →
    u.length=h → v.length=h → (u.map (code M)).sum=(v.map (code M)).sum → u.Perm v

def MarginsUnique (h : Nat) (E : Edge → Prop) : Prop :=
  ∀ u v : List Edge, (∀e∈u, E e) → (∀e∈v, E e) → u.length=h → v.length=h →
    (u.map Prod.fst).Perm (v.map Prod.fst) → (u.map Prod.snd).Perm (v.map Prod.snd) → u.Perm v

theorem order_three (P : Nat → Prop) : OrderUnique 3 P ↔ ListTripleBridge.Unique P := Iff.rfl

private theorem perm_sum {u v : List Nat} (eq : u.Perm v) : u.sum=v.sum := by
  induction eq with
  | nil => rfl
  | cons x e ih => simp only [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans p q ih jh => exact ih.trans jh

private theorem code_sum (M : Nat) (u : List Edge) :
    (u.map (code M)).sum=(u.map Prod.fst).sum+M*(u.map Prod.snd).sum := by
  induction u with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,ih,code,Nat.mul_add]
    omega

private theorem low_bound (K : Nat) (u : List Edge) (low : ∀e∈u, e.1≤K) :
    (u.map Prod.fst).sum ≤ K*u.length := by
  induction u with
  | nil => simp
  | cons e es ih =>
    have head := low e (.head _)
    have tail := ih (fun f hf => low f (.tail _ hf))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem high_le (M a b x y : Nat) (eq : a+M*x=b+M*y) (small : b<M) : x≤y := by
  rcases Nat.lt_or_ge y x with larger | le
  · have crossed := Nat.mul_le_mul_left M (show y+1≤x from larger)
    rw [Nat.mul_succ] at crossed
    omega
  · exact le

theorem code_injective (M : Nat) (p q : Edge) (lp : p.1<M) (lq : q.1<M)
    (same : code M p=code M q) : p=q := by
  change p.1+M*p.2=q.1+M*q.2 at same
  have high := Nat.le_antisymm (high_le M _ _ _ _ same lq) (high_le M _ _ _ _ same.symm lp)
  rw [high] at same
  exact Prod.ext (Nat.add_right_cancel same) high

private theorem map_support {α : Type} (f : α → Nat) (P : Nat → Prop) (u : List α)
    (inside : ∀a∈u,P (f a)) : ∀x∈u.map f,P x := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact inside a ha

/-- At every order, equality of radix-coded h-sums is equivalent to
the two equal-margin tests when the coordinate alphabets are B_h. -/
theorem iff_margins (h M K : Nat) (separate : K*h<M) (E : Edge → Prop)
    (X Y : Nat → Prop) (bx : OrderUnique h X) (by_ : OrderUnique h Y)
    (low : ∀e, E e → e.1≤K) (left : ∀e, E e → X e.1) (right : ∀e, E e → Y e.2) :
    CodedUnique h M E ↔ MarginsUnique h E := by
  constructor
  · intro encoded u v eu ev lu lv lx ly
    apply encoded u v eu ev lu lv
    rw [code_sum,code_sum,perm_sum lx,perm_sum ly]
  · intro margins u v eu ev lu lv eq
    rw [code_sum,code_sum] at eq
    have small (row : List Edge) (er : ∀e∈row,E e) (len : row.length=h) :
        (row.map Prod.fst).sum<M := by
      have bound := low_bound K row (fun e he => low e (er e he))
      rw [len] at bound
      exact Nat.lt_of_le_of_lt bound separate
    have hs := Nat.le_antisymm (high_le M _ _ _ _ eq (small v ev lv))
      (high_le M _ _ _ _ eq.symm (small u eu lu))
    rw [hs] at eq
    have ls := Nat.add_right_cancel eq
    apply margins u v eu ev lu lv
    · exact bx _ _ (map_support _ _ _ (fun e he => left e (eu e he)))
        (map_support _ _ _ (fun e he => left e (ev e he)))
        (by simpa only [List.length_map] using lu) (by simpa only [List.length_map] using lv) ls
    · exact by_ _ _ (map_support _ _ _ (fun e he => right e (eu e he)))
        (map_support _ _ _ (fun e he => right e (ev e he)))
        (by simpa only [List.length_map] using lu) (by simpa only [List.length_map] using lv) hs

end Erdos41.DigitEdgeCode
#print axioms Erdos41.DigitEdgeCode.order_three
#print axioms Erdos41.DigitEdgeCode.code_injective
#print axioms Erdos41.DigitEdgeCode.iff_margins
