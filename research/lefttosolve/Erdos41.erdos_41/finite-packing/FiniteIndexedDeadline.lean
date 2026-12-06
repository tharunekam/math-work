module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.FiniteIndexedDeadline

/-- Convert a violation on a one-based interval into a contradiction for
a zero-based finite row. The row outside the interval, apart from its
injectivity and triple uniqueness, may take arbitrary values. -/
theorem excludes (lo top : Nat) (bound : Nat → Nat)
    (violation : ∀a : Nat → Nat,
      (∀i j,lo<i → i≤top → lo<j → j≤top → a i=a j → i=j) →
      ListTripleBridge.Unique (fun x => ∃i,lo<i ∧ i≤top ∧ a i=x) →
      ∃i,lo<i ∧ i≤top ∧ bound i<a i)
    (values : Fin top → Nat) (injective : ∀i j,values i=values j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,values i=x))
    (cap : ∀i : Fin top,values i≤bound (i.val+1)) : False := by
  let a (i : Nat) := if h : i-1<top then values ⟨i-1,h⟩ else 0
  have index (i : Nat) (l : lo<i) (u : i≤top) : i-1<top := by omega
  have agree (i : Nat) (l : lo<i) (u : i≤top) :
      a i=values ⟨i-1,index i l u⟩ := dif_pos (index i l u)
  have inj : ∀i j,lo<i → i≤top → lo<j → j≤top → a i=a j → i=j := by
    intro i j il iu jl ju eq
    rw [agree i il iu,agree j jl ju] at eq
    have same := congrArg Fin.val (injective _ _ eq)
    change i-1=j-1 at same
    omega
  have inside (x : Nat) (hx : ∃i,lo<i ∧ i≤top ∧ a i=x) : ∃j,values j=x := by
    obtain ⟨i,il,iu,h⟩ := hx
    exact ⟨⟨i-1,index i il iu⟩,(agree i il iu).symm.trans h⟩
  obtain ⟨i,il,iu,over⟩ := violation a inj (fun l r hl hr =>
    unique l r (fun x hx => inside x (hl x hx)) (fun x hx => inside x (hr x hx)))
  have ok := cap ⟨i-1,index i il iu⟩
  change values ⟨i-1,index i il iu⟩≤bound (i-1+1) at ok
  rw [show i-1+1=i by omega] at ok
  rw [agree i il iu] at over
  exact Nat.not_lt_of_ge ok over

end Erdos41.FiniteIndexedDeadline
#print axioms Erdos41.FiniteIndexedDeadline.excludes
