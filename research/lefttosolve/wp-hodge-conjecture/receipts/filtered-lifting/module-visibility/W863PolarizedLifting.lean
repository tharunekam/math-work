module
prelude
public import Init.Data.Rat.Lemmas

public section

/-! A rational Gram matrix constructs a section on its image. Orthogonality
to the complexified kernel and adjointness of the Hodge components imply
that this particular rational representative has the required type. -/
namespace W863PolarizedLifting

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Matrix (n m : Nat) := Fin n → Fin m → Rat

private def total : (n : Nat) → Vec n → Rat
  | 0, _ => 0
  | n+1, v => v 0 + total n (fun i => v i.succ)

private theorem interchange (a b c d : Rat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc]

private theorem total_add (n : Nat) (x y : Vec n) :
    total n (fun i => x i + y i) = total n x + total n y := by
  induction n with
  | zero => exact (Rat.zero_add 0).symm
  | succ n ih =>
    simp only [total, ih]
    exact interchange _ _ _ _

private theorem total_neg (n : Nat) (x : Vec n) :
    total n (fun i => -x i) = -total n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Rat.neg_add]

private theorem total_scale (n : Nat) (t : Rat) (x : Vec n) :
    total n (fun i => t * x i) = t * total n x := by
  induction n with
  | zero => exact (Rat.mul_zero t).symm
  | succ n ih => simp only [total, ih, Rat.mul_add]

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Rat.zero_add _).trans ih

def act {n m : Nat} (A : Matrix n m) (x : Vec m) : Vec n :=
  fun i => total m (fun j => A i j * x j)

private theorem act_zero {n m : Nat} (A : Matrix n m) :
    act A (fun _ => 0) = fun _ => 0 := by
  funext i
  simp only [act, Rat.mul_zero, total_zero]

private theorem act_add {n m : Nat} (A : Matrix n m) (x y : Vec m) :
    act A (fun i => x i + y i) = fun i => act A x i + act A y i := by
  funext i
  simp only [act, Rat.mul_add, total_add]

private theorem act_sub {n m : Nat} (A : Matrix n m) (x y : Vec m) :
    act A (fun i => x i - y i) = fun i => act A x i - act A y i := by
  funext i
  simp only [act, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, total_add, total_neg]

private theorem act_scale {n m : Nat} (A : Matrix n m) (t : Rat) (x : Vec m) :
    act A (fun i => t * x i) = fun i => t * act A x i := by
  funext i
  have move (j : Fin m) : A i j * (t * x j) = t * (A i j * x j) :=
    by rw [← Rat.mul_assoc, Rat.mul_comm (A i j) t, Rat.mul_assoc]
  simp only [act, move, total_scale]

/-- The columns of B are rational kernel vectors; the rows of D are their
polarization covectors. G is the inverse of their Gram matrix D B. -/
def project {n r : Nat} (B : Matrix n r) (D : Matrix r n) (G : Matrix r r)
    (x : Vec n) : Vec n := fun i => x i - act B (act G (act D x)) i

theorem project_add {n r : Nat} (B : Matrix n r) (D : Matrix r n) (G : Matrix r r)
    (x y : Vec n) : project B D G (fun i => x i + y i) =
      fun i => project B D G x i + project B D G y i := by
  funext i
  simp only [project, act_add, Rat.sub_eq_add_neg, Rat.neg_add]
  exact interchange _ _ _ _

theorem project_scale {n r : Nat} (B : Matrix n r) (D : Matrix r n) (G : Matrix r r)
    (t : Rat) (x : Vec n) : project B D G (fun i => t * x i) =
      fun i => t * project B D G x i := by
  funext i
  simp only [project, act_scale, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

theorem project_orthogonal {n r : Nat} (B : Matrix n r) (D : Matrix r n) (G : Matrix r r)
    (rightInv : ∀ t : Vec r, act D (act B (act G t)) = t) (x : Vec n) :
    act D (project B D G x) = fun _ => 0 := by
  unfold project
  rw [act_sub, rightInv]
  funext i
  exact Rat.sub_self

theorem project_fixes {n r : Nat} (B : Matrix n r) (D : Matrix r n) (G : Matrix r r)
    {x : Vec n} (hx : act D x = fun _ => 0) : project B D G x = x := by
  funext i
  simp only [project, hx, act_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem project_idempotent {n r : Nat} (B : Matrix n r) (D : Matrix r n) (G : Matrix r r)
    (rightInv : ∀ t : Vec r, act D (act B (act G t)) = t) (x : Vec n) :
    project B D G (project B D G x) = project B D G x :=
  project_fixes B D G (project_orthogonal B D G rightInv x)

theorem project_kills_kernel {n r : Nat} (B : Matrix n r) (D : Matrix r n) (G : Matrix r r)
    (leftInv : ∀ t : Vec r, act G (act D (act B t)) = t) (t : Vec r) :
    project B D G (act B t) = fun _ => 0 := by
  funext i
  simp only [project, leftInv, Rat.sub_self]

/-- The scalar span of the indicated vectors, without a choice of coordinates
on the space containing them. -/
inductive Span {E S I : Type} (zero : E) (add : E → E → E) (scale : S → E → E)
    (b : I → E) : E → Prop
  | zero_mem : Span zero add scale b zero
  | gen (i : I) : Span zero add scale b (b i)
  | add_mem {x y : E} : Span zero add scale b x → Span zero add scale b y →
      Span zero add scale b (add x y)
  | smul_mem (a : S) {x : E} : Span zero add scale b x → Span zero add scale b (scale a x)

/-- Only the vanishing properties of the polarization are needed on the
extended space. In the complex application S is ℂ. -/
structure Pairing (E S : Type) where
  zero : E
  add : E → E → E
  scale : S → E → E
  scalarZero : S
  pair : E → E → S
  zero_left : ∀ v, pair zero v = scalarZero
  add_left : ∀ y z v, pair y v = scalarZero → pair z v = scalarZero →
    pair (add y z) v = scalarZero
  scale_left : ∀ a y v, pair y v = scalarZero → pair (scale a y) v = scalarZero

abbrev Kernel {E S I : Type} (P : Pairing E S) (b : I → E) := Span P.zero P.add P.scale b

theorem orthogonal_span {E S I : Type} (P : Pairing E S) (b : I → E) {v : E}
    (test : ∀ i, P.pair (b i) v = P.scalarZero) {y : E} (hy : Kernel P b y) :
    P.pair y v = P.scalarZero := by
  induction hy with
  | zero_mem => exact P.zero_left v
  | gen i => exact test i
  | add_mem _ _ h₁ h₂ => exact P.add_left _ _ _ h₁ h₂
  | smul_mem a _ h => exact P.scale_left a _ _ h

/-- Hodge--Riemann positivity implies restricted nondegeneracy: a
kernel containing the conjugate Weil transform of v contains a vector
pairing nontrivially with v whenever v is nonzero. -/
theorem kernel_nondegenerate_of_weil {E S I : Type} (P : Pairing E S) (b : I → E)
    (weilConj : E → E) (stable : ∀ v, Kernel P b v → Kernel P b (weilConj v))
    (polarized : ∀ v, Kernel P b v → v ≠ P.zero → P.pair (weilConj v) v ≠ P.scalarZero)
    (v : E) (hv : Kernel P b v) (orth : ∀ y, Kernel P b y → P.pair y v = P.scalarZero) :
    v = P.zero := by
  apply Classical.byContradiction
  intro ne
  exact polarized v hv ne (orth (weilConj v) (stable v hv))

/-- A Hodge summand and its polar-dual summand give adjoint component maps
when the two off-diagonal pairings with their complementary summands vanish. -/
theorem adjoint_of_orthogonal_blocks {E S : Type} (P : Pairing E S)
    (plus : S → S → S) (add_zero : ∀ s, plus s P.scalarZero = s)
    (bilinL : ∀ a b x, P.pair (P.add a b) x = plus (P.pair a x) (P.pair b x))
    (bilinR : ∀ x a b, P.pair x (P.add a b) = plus (P.pair x a) (P.pair x b))
    (T adj rest restAdj : E → E)
    (split : ∀ x, P.add (T x) (rest x) = x)
    (splitAdj : ∀ y, P.add (adj y) (restAdj y) = y)
    (offL : ∀ y x, P.pair (restAdj y) (T x) = P.scalarZero)
    (offR : ∀ y x, P.pair (adj y) (rest x) = P.scalarZero) (y x : E) :
    P.pair y (T x) = P.pair (adj y) x := by
  calc
    P.pair y (T x) = P.pair (P.add (adj y) (restAdj y)) (T x) :=
      congrArg (fun v => P.pair v (T x)) (splitAdj y).symm
    _ = P.pair (adj y) (T x) := by rw [bilinL, offL, add_zero]
    _ = P.pair (adj y) (P.add (T x) (rest x)) := by rw [bilinR, offR, add_zero]
    _ = P.pair (adj y) x := congrArg (P.pair (adj y)) (split x)

/-- If T(v) lies in the kernel and T has a kernel-preserving adjoint, then
T(v) vanishes for each v in the orthogonal complement of the kernel. -/
theorem adjoint_component_zero {E S I : Type} (P : Pairing E S) (b : I → E)
    (nondeg : ∀ z, Kernel P b z → (∀ y, Kernel P b y → P.pair y z = P.scalarZero) → z = P.zero)
    (T adj : E → E) (duality : ∀ y z, P.pair y (T z) = P.pair (adj y) z)
    (stable : ∀ y, Kernel P b y → Kernel P b (adj y)) {v : E}
    (orth : ∀ i, P.pair (b i) v = P.scalarZero) (belongs : Kernel P b (T v)) :
    T v = P.zero := by
  apply nondeg _ belongs
  intro y hy
  rw [duality]
  exact orthogonal_span P b orth (stable y hy)

/-- A rational lift x of a typed quotient class has a rational lift of the
same type, given explicitly by the Gram projection. Allowed types are the
common kernel of the indicated unwanted Hodge components. -/
theorem typed_representative {n r : Nat} {E S W F J : Type}
    (B : Matrix n r) (D : Matrix r n) (G : Matrix r r)
    (rightInv : ∀ t : Vec r, act D (act B (act G t)) = t)
    (P : Pairing E S) (embed : Vec n → E) (q : Vec n → W)
    (kernelColumns : ∀ x t, q (fun i => x i - act B t i) = q x)
    (compat : ∀ i v, act D v i = 0 →
      P.pair (embed (fun h => B h i)) (embed v) = P.scalarZero)
    (u : E → F) (embedW : W → F) (square : ∀ v, u (embed v) = embedW (q v))
    (zeroF : F) (ker : ∀ y, u y = zeroF → Kernel P (fun i => embed (fun h => B h i)) y)
    (nondeg : ∀ z, Kernel P (fun i => embed (fun h => B h i)) z →
      (∀ y, Kernel P (fun i => embed (fun h => B h i)) y → P.pair y z = P.scalarZero) →
      z = P.zero)
    (T adj : J → E → E) (target : J → F → F)
    (duality : ∀ i y v, P.pair y (T i v) = P.pair (adj i y) v)
    (stable : ∀ i y, Kernel P (fun l => embed (fun h => B h l)) y →
      Kernel P (fun l => embed (fun h => B h l)) (adj i y))
    (intertwine : ∀ i y, u (T i y) = target i (u y)) (x : Vec n)
    (typed : ∀ i, target i (embedW (q x)) = zeroF) :
    q (project B D G x) = q x ∧ ∀ i, T i (embed (project B D G x)) = P.zero := by
  have same := kernelColumns x (act G (act D x))
  refine ⟨same, fun i => ?_⟩
  apply adjoint_component_zero P _ nondeg (T i) (adj i) (duality i) (stable i)
  · intro l
    exact compat l _ (congrFun (project_orthogonal B D G rightInv x) l)
  · apply ker
    rw [intertwine, square]
    exact (congrArg (fun w => target i (embedW w)) same).trans (typed i)

end W863PolarizedLifting
