prelude
import Init.Core

namespace LinearJoinPattern

universe u v w

/-- A point predicate is closed under the specified ternary joins. -/
def Closed {A : Type u} (joins : A → A → A → Prop) (points : A → Prop) : Prop :=
  ∀ {x y z : A}, joins x y z → points x → points y → points z

/-- Membership in every closed point set containing the three seed points. -/
def Generated {A : Type u} (joins : A → A → A → Prop) (seed : Fin 3 → A) (x : A) : Prop :=
  ∀ points : A → Prop, (∀ i, points (seed i)) → Closed joins points → points x

theorem seed_generated {A : Type u} (joins : A → A → A → Prop)
    (seed : Fin 3 → A) (i : Fin 3) : Generated joins seed (seed i) :=
  fun _ hs _ => hs i

theorem join_generated {A : Type u} {joins : A → A → A → Prop}
    {seed : Fin 3 → A} {x y z : A} (step : joins x y z)
    (hx : Generated joins seed x) (hy : Generated joins seed y) : Generated joins seed z :=
  fun points hs closed => closed step (hx points hs closed) (hy points hs closed)

/-- Each source join has a verified target join after applying the point map. -/
theorem map_generated {A : Type u} {B : Type v}
    {source : A → A → A → Prop} {target : B → B → B → Prop}
    (f : A → B) (maps : ∀ {x y z}, source x y z → target (f x) (f y) (f z))
    {seed : Fin 3 → A} {x : A} (hx : Generated source seed x) :
    Generated target (fun i => f (seed i)) (f x) :=
  fun points hs closed =>
    hx (fun a => points (f a)) hs (fun step p q => closed (maps step) p q)

/-- No injection from one more than the plane capacity has every value inside. -/
def Capacity {B : Type v} (points : B → Prop) (n : Nat) : Prop :=
  ∀ family : Fin (Nat.succ n) → B, (∀ i, points (family i)) →
    (∀ i j, family i = family j → i = j) → False

/-- A linear embedding preserving the finite join requirements is a special
case. Injectivity is required only on the displayed certificate points. -/
theorem finite_plane_obstruction {A : Type u} {B : Type v}
    {source : A → A → A → Prop} {target : B → B → B → Prop}
    (f : A → B) (maps : ∀ {x y z}, source x y z → target (f x) (f y) (f z))
    (seed : Fin 3 → A) {n : Nat} (family : Fin (Nat.succ n) → A)
    (trace : ∀ i, Generated source seed (family i))
    (separate : ∀ i j, f (family i) = f (family j) → i = j)
    (plane : B → Prop) (inside : ∀ i, plane (f (seed i)))
    (closed : Closed target plane) (bound : Capacity plane n) : False :=
  bound (fun i => f (family i))
    (fun i => map_generated f maps (trace i) plane inside closed) separate

/-- In a ternary translation model with plane size at most 27, a transported
28-point triangle certificate contradicts the existence of a plane cover. -/
theorem no_transported_28 {A : Type u} {B : Type v} {Plane : Type w}
    {source : A → A → A → Prop} {target : B → B → B → Prop}
    (f : A → B) (maps : ∀ {x y z}, source x y z → target (f x) (f y) (f z))
    (seed : Fin 3 → A) (family : Fin 28 → A)
    (trace : ∀ i, Generated source seed (family i))
    (distinct : ∀ i j, family i = family j → i = j)
    (injective : ∀ x y, f x = f y → x = y)
    (member : Plane → B → Prop)
    (cover : ∀ triangle : Fin 3 → B, Exists (fun p : Plane => ∀ i, member p (triangle i)))
    (closed : ∀ p, Closed target (member p)) (bound : ∀ p, Capacity (member p) 27) :
    False :=
  match cover (fun i => f (seed i)) with
  | Exists.intro p hs =>
    finite_plane_obstruction f maps seed family trace
      (fun i j h => distinct i j (injective (family i) (family j) h))
      (member p) hs (closed p) (bound p)

end LinearJoinPattern

#print axioms LinearJoinPattern.seed_generated
#print axioms LinearJoinPattern.join_generated
#print axioms LinearJoinPattern.map_generated
#print axioms LinearJoinPattern.finite_plane_obstruction
#print axioms LinearJoinPattern.no_transported_28

