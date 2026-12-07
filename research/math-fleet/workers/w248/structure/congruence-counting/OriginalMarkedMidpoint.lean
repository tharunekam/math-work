prelude
import Init.Omega
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Lemmas
import Init.TacticsExtra

namespace MO515077.MarkedMidpoint

structure GroupOps (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one
  inv_one : inv one = one
  inv_inv : ∀ x, inv (inv x) = x
  inv_product : ∀ x y, inv (mul x y) = mul (inv y) (inv x)

variable {G : Type} (M : GroupOps G)

def product : List G → G
  | [] => M.one
  | x::xs => M.mul x (product xs)

theorem product_append (a b : List G) :
    product M (a++b) = M.mul (product M a) (product M b) := by
  induction a with
  | nil => simp [product, M.one_mul]
  | cons x xs ih => simp [product, ih, M.assoc]

theorem reverse_inverse (a : List G) :
    product M (a.reverse.map M.inv) = M.inv (product M a) := by
  induction a with
  | nil => simp [product, M.inv_one]
  | cons x xs ih => simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, product_append, product, M.mul_one, ih, M.inv_product]

def InBall (allowed : G → Prop) (k : Nat) (x : G) : Prop :=
  ∃ w : List G, w.length ≤ k ∧ (∀ t ∈ w, allowed t) ∧ product M w = x

theorem inverse_in_ball {allowed : G → Prop} (closed : ∀ t, allowed t → allowed (M.inv t))
    {k : Nat} {x : G} (hx : InBall M allowed k x) : InBall M allowed k (M.inv x) := by
  obtain ⟨w, hw, marks, rfl⟩ := hx
  refine ⟨w.reverse.map M.inv, by simpa using hw, ?_, reverse_inverse M w⟩
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact closed u (marks u (by simpa using hu))

theorem product_in_ball {allowed : G → Prop} {k l : Nat} {x y : G}
    (hx : InBall M allowed k x) (hy : InBall M allowed l y) :
    InBall M allowed (k+l) (M.mul x y) := by
  obtain ⟨v, hv, mv, rfl⟩ := hx
  obtain ⟨w, hw, mw, rfl⟩ := hy
  refine ⟨v++w, by simp only [List.length_append]; omega, ?_, product_append M v w⟩
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact mv t h
  · exact mw t h

theorem balanced_split {allowed : G → Prop} (closed : ∀ t, allowed t → allowed (M.inv t))
    (k l : Nat) (z : G) :
    InBall M allowed (k+l) z ↔ ∃ x y, InBall M allowed k x ∧ InBall M allowed l y ∧
                                      M.mul x (M.inv y) = z := by
  constructor
  · rintro ⟨w, hw, marks, rfl⟩
    let p := w.take k
    let q := w.drop k
    have cat : p++q=w := List.take_append_drop k w
    have hp : InBall M allowed k (product M p) := by
      refine ⟨p, by simpa only [p, List.length_take] using Nat.min_le_left k w.length, ?_, rfl⟩
      intro t ht
      exact marks t (cat ▸ List.mem_append_left q ht)
    have hq : InBall M allowed l (product M q) := by
      refine ⟨q, by simp only [q,List.length_drop]; omega, ?_, rfl⟩
      intro t ht
      exact marks t (cat ▸ List.mem_append_right p ht)
    refine ⟨_,_,hp,inverse_in_ball M closed hq,?_⟩
    rw [M.inv_inv, ← product_append, cat]
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact product_in_ball M hx (inverse_in_ball M closed hy)

theorem move_marks (A B H X Y : G) :
    M.mul X (M.inv Y) = M.mul A (M.mul H B) ↔
    M.mul (M.inv A) X = M.mul H (M.mul B Y) := by
  constructor
  · intro eq
    calc
      M.mul (M.inv A) X = M.mul (M.inv A) (M.mul (M.mul X (M.inv Y)) Y) := by
        rw [M.assoc X, M.inv_mul, M.mul_one]
      _ = M.mul (M.inv A) (M.mul (M.mul A (M.mul H B)) Y) := by rw [eq]
      _ = M.mul H (M.mul B Y) := by
        rw [M.assoc A, ← M.assoc (M.inv A) A, M.inv_mul, M.one_mul, M.assoc H B Y]
  · intro eq
    calc
      M.mul X (M.inv Y) = M.mul (M.mul A (M.mul (M.inv A) X)) (M.inv Y) := by
        rw [← M.assoc A (M.inv A), M.mul_inv, M.one_mul]
      _ = M.mul (M.mul A (M.mul H (M.mul B Y))) (M.inv Y) := by rw [eq]
      _ = M.mul A (M.mul H B) := by
        rw [M.assoc A, M.assoc H, M.assoc B, M.mul_inv, M.mul_one]

theorem marked_ball_iff {allowed : G → Prop} (closed : ∀ t, allowed t → allowed (M.inv t))
    (k l : Nat) (A H B : G) :
    InBall M allowed (k+l) (M.mul A (M.mul H B)) ↔
    ∃ X Y, InBall M allowed k X ∧ InBall M allowed l Y ∧
           M.mul (M.inv A) X = M.mul H (M.mul B Y) := by
  rw [balanced_split M closed]
  constructor
  · rintro ⟨X,Y,hx,hy,h⟩
    exact ⟨X,Y,hx,hy,(move_marks M A B H X Y).mp h⟩
  · rintro ⟨X,Y,hx,hy,h⟩
    exact ⟨X,Y,hx,hy,(move_marks M A B H X Y).mpr h⟩

#print axioms balanced_split
#print axioms move_marks
#print axioms marked_ball_iff

end MO515077.MarkedMidpoint
