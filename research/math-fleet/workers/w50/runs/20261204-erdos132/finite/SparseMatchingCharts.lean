import Init

namespace Erdos132.SparseMatchingCharts

universe u

/-- The five sites off the marked edges, followed by their two disjoint pairs. -/
inductive TwoSite where
  | base : Fin 5 → TwoSite
  | left : Bool → TwoSite
  | right : Bool → TwoSite
  deriving DecidableEq

inductive CornerSite where
  | base : Fin 5 → CornerSite
  | left
  | right
  deriving DecidableEq

def cornerMap (i j : Bool) : CornerSite → TwoSite
  | .base b => .base b
  | .left => .left i
  | .right => .right j

theorem cornerMap_injective (i j : Bool) : ∀ x y, cornerMap i j x = cornerMap i j y → x=y := by
  intro x y h
  cases x <;> cases y <;> simp_all [cornerMap]

structure Corner (α : Type u) where
  base : Fin 5 → Fin 5 → α
  left : Fin 5 → α
  right : Fin 5 → α
  join : α

def cornerOf {α : Type u} (g : CornerSite → CornerSite → α) : Corner α where
  base a b := g (.base a) (.base b)
  left a := g (.base a) .left
  right a := g (.base a) .right
  join := g .left .right

structure TwoRows (α : Type u) where
  base : Fin 5 → Fin 5 → α
  left : Bool → Fin 5 → α
  right : Bool → Fin 5 → α
  joins : Bool → Bool → α

def twoRows {α : Type u} (d : TwoSite → TwoSite → α) : TwoRows α where
  base a b := d (.base a) (.base b)
  left i a := d (.base a) (.left i)
  right j a := d (.base a) (.right j)
  joins i j := d (.left i) (.right j)

def TwoRows.corner {α : Type u} (r : TwoRows α) (i j : Bool) : Corner α :=
  ⟨r.base,r.left i,r.right j,r.joins i j⟩

theorem corner_restriction {α : Type u} (d : TwoSite → TwoSite → α) (i j : Bool) :
    (twoRows d).corner i j = cornerOf (fun a b => d (cornerMap i j a) (cornerMap i j b)) := rfl

def TwoRows.graph {α : Type u} (r : TwoRows α) (marked : α) : TwoSite → TwoSite → α
  | .base i, .base j => r.base i j
  | .base i, .left j => r.left j i
  | .left j, .base i => r.left j i
  | .base i, .right j => r.right j i
  | .right j, .base i => r.right j i
  | .left i, .right j => r.joins i j
  | .right j, .left i => r.joins i j
  | .left _, .left _ => marked
  | .right _, .right _ => marked

/-- The four seven-site restrictions and the two marked edges recover every
off-diagonal entry of the physical nine-site squared-distance matrix. -/
theorem two_agrees {α : Type u} (d : TwoSite → TwoSite → α) (m : α)
    (symm : ∀ x y,d x y=d y x)
    (left : ∀ i j : Bool,i≠j → d (.left i) (.left j)=m)
    (right : ∀ i j : Bool,i≠j → d (.right i) (.right j)=m)
    (x y : TwoSite) (ne : x≠y) : (twoRows d).graph m x y = d x y := by
  cases x with
  | base a => cases y <;> rfl
  | left i =>
    cases y with
    | base a => exact symm _ _
    | left j => exact (left i j (fun h => ne (congrArg TwoSite.left h))).symm
    | right j => rfl
  | right i =>
    cases y with
    | base a => exact symm _ _
    | left j => exact symm _ _
    | right j => exact (right i j (fun h => ne (congrArg TwoSite.right h))).symm

theorem two_from_seven {α : Type u} (d : TwoSite → TwoSite → α) (m : α)
    (symm : ∀ x y,d x y=d y x)
    (left : ∀ i j : Bool,i≠j → d (.left i) (.left j)=m)
    (right : ∀ i j : Bool,i≠j → d (.right i) (.right j)=m)
    (kept : Corner α → Prop)
    (every : ∀ i j, kept (cornerOf (fun a b => d (cornerMap i j a) (cornerMap i j b)))) :
    ∃ r : TwoRows α, (∀ i j,kept (r.corner i j)) ∧
      ∀ x y,x≠y → r.graph m x y=d x y :=
  ⟨twoRows d,every,two_agrees d m symm left right⟩

/-- Two new sites on a common base. This covers the one-edge case with
seven neutral sites, as well as the two consecutive lower classification steps. -/
inductive TwoTips (n : Nat) where
  | base : Fin n → TwoTips n
  | tip : Bool → TwoTips n
  deriving DecidableEq

inductive OneTip (n : Nat) where
  | base : Fin n → OneTip n
  | tip
  deriving DecidableEq

def tipMap {n : Nat} (i : Bool) : OneTip n → TwoTips n
  | .base j => .base j
  | .tip => .tip i

theorem tipMap_injective {n : Nat} (i : Bool) : ∀ x y, @tipMap n i x=tipMap i y → x=y := by
  intro x y h
  cases x <;> cases y <;> simp_all [tipMap]

structure TwoStars (n : Nat) (α : Type u) where
  base : Fin n → Fin n → α
  spokes : Bool → Fin n → α

def twoStars {n : Nat} {α : Type u} (d : TwoTips n → TwoTips n → α) : TwoStars n α where
  base a b := d (.base a) (.base b)
  spokes i a := d (.base a) (.tip i)

def TwoStars.graph {n : Nat} {α : Type u} (s : TwoStars n α) (m : α) : TwoTips n → TwoTips n → α
  | .base a,.base b => s.base a b
  | .base a,.tip i => s.spokes i a
  | .tip i,.base a => s.spokes i a
  | .tip _,.tip _ => m

theorem tips_agree {n : Nat} {α : Type u} (d : TwoTips n → TwoTips n → α) (m : α)
    (symm : ∀ x y,d x y=d y x) (mark : ∀ i j : Bool,i≠j → d (.tip i) (.tip j)=m)
    (x y : TwoTips n) (ne : x≠y) : (twoStars d).graph m x y=d x y := by
  cases x with
  | base a => cases y <;> rfl
  | tip i =>
    cases y with
    | base a => exact symm _ _
    | tip j => exact (mark i j (fun h => ne (congrArg TwoTips.tip h))).symm

theorem two_from_stars {n : Nat} {α : Type u} (d : TwoTips n → TwoTips n → α) (m : α)
    (symm : ∀ x y,d x y=d y x) (mark : ∀ i j : Bool,i≠j → d (.tip i) (.tip j)=m)
    (kept : (Fin n → Fin n → α) → (Fin n → α) → Prop)
    (every : ∀ i,kept (fun a b => d (tipMap i (.base a)) (tipMap i (.base b)))
      (fun a => d (tipMap i (.base a)) (tipMap i .tip))) :
    ∃ s : TwoStars n α, (∀ i,kept s.base (s.spokes i)) ∧
      ∀ x y,x≠y → s.graph m x y=d x y :=
  ⟨twoStars d,every,tips_agree d m symm mark⟩

end Erdos132.SparseMatchingCharts
#print axioms Erdos132.SparseMatchingCharts.cornerMap_injective
#print axioms Erdos132.SparseMatchingCharts.two_agrees
#print axioms Erdos132.SparseMatchingCharts.two_from_seven
#print axioms Erdos132.SparseMatchingCharts.tipMap_injective
#print axioms Erdos132.SparseMatchingCharts.tips_agree
#print axioms Erdos132.SparseMatchingCharts.two_from_stars
