import Init.Data.Rat.Lemmas

noncomputable section

local notation "ℕ" => Nat

local notation "ℚ" => Rat

set_option maxHeartbeats 100000000

set_option maxRecDepth 100000

namespace Nat
def factorial : ℕ → ℕ
  | 0 => 1
  | succ n => succ n * factorial n
end Nat

namespace EuclideanMidpointRigidity.Jet

inductive Tree where
  | direction
  | k (u v : Tree)
  | j (p u v : Tree)
  | hess (p q u v : Tree)
  | third (p q r u v : Tree)
  | fourth (p q r s u v : Tree)
  deriving DecidableEq, Inhabited, Repr

/-- Preorder traversal. The constructor fixes the arity of each node. -/
def Tree.code : Tree → List ℕ
  | .direction => [0]
  | .k u v => 1 :: (u.code ++ v.code)
  | .j p u v => 2 :: (p.code ++ u.code ++ v.code)
  | .hess p q u v => 3 :: (p.code ++ q.code ++ u.code ++ v.code)
  | .third p q r u v => 4 :: (p.code ++ q.code ++ r.code ++ u.code ++ v.code)
  | .fourth p q r s u v => 5 :: (p.code ++ q.code ++ r.code ++ s.code ++ u.code ++ v.code)

def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLE as bs else decide (a < b)

def insertTree (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y :: ys => if lexLE x.code y.code then x :: y :: ys else y :: insertTree x ys

def branch (spatial : List Tree) (l r : Tree) : Option Tree :=
  match spatial with
  | [] => some (.k l r)
  | [a] => some (.j a l r)
  | [a,b] => some (.hess a b l r)
  | [a,b,c] => some (.third a b c l r)
  | [a,b,c,d] => some (.fourth a b c d l r)
  | _ => none

/-- Build the canonical representative under the two input symmetries. -/
def product (spatial : List Tree) (u v : Tree) : Option Tree :=
  let args := spatial.foldr insertTree []
  if lexLE u.code v.code then branch args u v else branch args v u

structure Term where
  tree : Tree
  power : ℕ
  coeff : ℚ
  deriving DecidableEq, Inhabited, Repr

abbrev TimePolynomial := List Term

def combine (m : Term) : TimePolynomial → TimePolynomial
  | [] => if m.coeff = 0 then [] else [m]
  | n :: ns =>
    if m.tree = n.tree ∧ m.power = n.power then
      if m.coeff + n.coeff = 0 then ns else {m with coeff := m.coeff+n.coeff} :: ns
    else n :: combine m ns

def collect (p : TimePolynomial) : TimePolynomial := p.foldr combine []

def scale (s : ℚ) (p : TimePolynomial) : TimePolynomial :=
  p.map (fun m ↦ {m with coeff := s*m.coeff})

def same (p q : TimePolynomial) : Bool := (collect (p ++ scale (-1) q)).isEmpty

def differentiate (p : TimePolynomial) : TimePolynomial :=
  p.filterMap fun m ↦ if m.power = 0 then none else
    some {m with power := m.power-1, coeff := m.coeff*m.power}

def atTime (p : TimePolynomial) (t : ℚ) : TimePolynomial :=
  collect (p.map (fun m ↦ {m with power := 0, coeff := m.coeff*t^m.power}))

/-- The inverse of the second time derivative with zero data at `±1`. -/
def dirichlet (p : TimePolynomial) : TimePolynomial :=
  collect (p.flatMap fun m ↦
    let k : ℕ := m.power+2
    let a := m.coeff/((k:ℚ)*(k-1))
    [⟨m.tree,k,a⟩,⟨m.tree,k%2,-a⟩])



def compositions : ℕ → ℕ → List (List ℕ)
  | n, 0 => if n = 0 then [[]] else []
  | n, k+1 => (List.range n).flatMap fun i ↦
      (compositions (n-(i+1)) k).map ((i+1) :: ·)

def choices {α : Type _} : List (List α) → List (List α)
  | [] => [[]]
  | p :: ps => p.flatMap fun m ↦ (choices ps).map (m :: ·)

def productTerm (ps : List Term) (u v : Term) : Option Term := do
  let tree ← product (ps.map Term.tree) u.tree v.tree
  return ⟨tree,(ps.map Term.power).sum+u.power+v.power,(ps.map Term.coeff).prod*u.coeff*v.coeff⟩

def applyProduct (positions : List TimePolynomial) (left right : TimePolynomial) : TimePolynomial :=
  (choices positions).flatMap fun ps ↦
    left.flatMap fun u ↦ right.filterMap (productTerm ps u)

def forcing (σ : ℚ) (paths : List TimePolynomial) (n : ℕ) : TimePolynomial :=
  collect ((List.range (n-1)).flatMap fun s ↦
    (compositions n (s+2)).flatMap fun ds ↦
      let positions := (ds.take s).map (fun j ↦ paths[j]?.getD [])
      match ds.drop s with
      | [i,j] => scale (-σ/(s.factorial:ℚ))
          (applyProduct positions (differentiate (paths[i]?.getD [])) (differentiate (paths[j]?.getD [])))
      | _ => [])

def signedPaths (σ : ℚ) : List TimePolynomial :=
  [2,3,4,5,6].foldl (fun paths n ↦ paths ++ [dirichlet (forcing σ paths n)])
    [[],[⟨.direction,1,1⟩]]

def midpointCoefficient (n : ℕ) : TimePolynomial :=
  collect (atTime ((signedPaths 1)[n]?.getD []) 0 ++ atTime ((signedPaths (-1))[n]?.getD []) 0)

/-- Check the ODE and both endpoint values independently of the integration
formula, for every nontrivial coefficient of a single sign. -/
def boundaryEquations (σ : ℚ) : Bool :=
  let paths := signedPaths σ
  [2,3,4,5,6].all fun n ↦
    let p := paths[n]?.getD []
    same (differentiate (differentiate p)) (forcing σ paths n) &&
      same (atTime p (-1)) [] && same (atTime p 1) []

def canonical : Tree → Tree
  | .direction => .direction
  | t@(.k u v) => (product [] (canonical u) (canonical v)).getD t
  | t@(.j p u v) => (product [canonical p] (canonical u) (canonical v)).getD t
  | t@(.hess p q u v) => (product [canonical p,canonical q] (canonical u) (canonical v)).getD t
  | t@(.third p q r u v) =>
    (product [canonical p,canonical q,canonical r] (canonical u) (canonical v)).getD t
  | t@(.fourth p q r s u v) =>
    (product [canonical p,canonical q,canonical r,canonical s] (canonical u) (canonical v)).getD t

def literal (rows : List (ℚ × Tree)) : TimePolynomial :=
  rows.map fun (q,t) ↦ ⟨canonical t,0,q⟩

/-- The twenty terms with three undifferentiated products and one first
derivative. Spatial arguments of `j` are always written first. -/
def affineSixth : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let l := Tree.k h k
  let m := Tree.k h l
  let n := Tree.k k k
  let L := Tree.k h
  let U := Tree.j h k h
  let V := Tree.j k h h
  let T := Tree.j h h h
  scale (1/180) (literal [
    (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
    (2,L (.k k T)), (4,L (.j h l h)), (12,L (.j h k k)),
    (-18,L (.j k k h)), (-6,L (.j l h h)),
    (12,.k k (L T)), (-16,.k k U), (26,.k k V), (-12,.k l T),
    (24,.j h m h), (-8,.j h n h), (-4,.j h l k),
    (-32,.j k l h), (9,.j k k k), (12,.j l k h),
    (-22,.j m h h), (14,.j n h h)])

/-- The seven terms containing second or third spatial derivatives. -/
def higherSixth : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let U := Tree.j h h h
  let V := Tree.hess h h h h
  let W := Tree.third h h h h h
  literal [
    (1/90,.k h W), (-1/45,.j h h V), (7/180,.j V h h),
    (-1/180,.hess h h h U), (1/60,.hess h U h h),
    (-1/45,.third h h h h k), (1/40,.third h h k h h)]

def quartic : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let u := Tree.j h h h
  literal [(1/6,.k h u),(5/12,.j k h h),(-1/3,.j h h k)]

end EuclideanMidpointRigidity.Jet

namespace EuclideanMidpointRigidity.Jet.DirichletTables
open EuclideanMidpointRigidity.Jet.Tree (direction)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

private def withSign (negative : Bool) (q : ℚ) : ℚ := if negative then -q else q

private def tree1 : Tree := .k direction direction
private def tree2 : Tree := .j direction direction direction
private def tree3 : Tree := .k direction tree1
private def tree4 : Tree := .hess direction direction direction direction
private def tree5 : Tree := .j tree1 direction direction
private def tree6 : Tree := .j direction direction tree1
private def tree7 : Tree := .k direction tree2
private def tree8 : Tree := .k direction tree3
private def tree9 : Tree := .k tree1 tree1
private def tree10 : Tree := .third direction direction direction direction direction
private def tree11 : Tree := .hess direction tree1 direction direction
private def tree12 : Tree := .hess direction direction direction tree1
private def tree13 : Tree := .j tree2 direction direction
private def tree14 : Tree := .j tree3 direction direction
private def tree15 : Tree := .j tree1 direction tree1
private def tree16 : Tree := .j direction direction tree2
private def tree17 : Tree := .j direction direction tree3
private def tree18 : Tree := .j direction tree1 tree1
private def tree19 : Tree := .k direction tree4
private def tree20 : Tree := .k direction tree5
private def tree21 : Tree := .k direction tree6
private def tree22 : Tree := .k direction tree7
private def tree23 : Tree := .k direction tree8
private def tree24 : Tree := .k direction tree9
private def tree25 : Tree := .k tree1 tree2
private def tree26 : Tree := .k tree1 tree3
private def tree27 : Tree := .fourth direction direction direction direction direction direction
private def tree28 : Tree := .third direction direction tree1 direction direction
private def tree29 : Tree := .third direction direction direction direction tree1
private def tree30 : Tree := .hess direction tree2 direction direction
private def tree31 : Tree := .hess direction tree3 direction direction
private def tree32 : Tree := .hess tree1 tree1 direction direction
private def tree33 : Tree := .hess direction tree1 direction tree1
private def tree34 : Tree := .hess direction direction direction tree2
private def tree35 : Tree := .hess direction direction direction tree3
private def tree36 : Tree := .hess direction direction tree1 tree1
private def tree37 : Tree := .j tree4 direction direction
private def tree38 : Tree := .j tree5 direction direction
private def tree39 : Tree := .j tree6 direction direction
private def tree40 : Tree := .j tree7 direction direction
private def tree41 : Tree := .j tree8 direction direction
private def tree42 : Tree := .j tree9 direction direction
private def tree43 : Tree := .j tree2 direction tree1
private def tree44 : Tree := .j tree3 direction tree1
private def tree45 : Tree := .j tree1 direction tree2
private def tree46 : Tree := .j tree1 direction tree3
private def tree47 : Tree := .j tree1 tree1 tree1
private def tree48 : Tree := .j direction direction tree4
private def tree49 : Tree := .j direction direction tree5
private def tree50 : Tree := .j direction direction tree6
private def tree51 : Tree := .j direction direction tree7
private def tree52 : Tree := .j direction direction tree8
private def tree53 : Tree := .j direction direction tree9
private def tree54 : Tree := .j direction tree1 tree2
private def tree55 : Tree := .j direction tree1 tree3
private def tree56 : Tree := .k direction tree10
private def tree57 : Tree := .k direction tree11
private def tree58 : Tree := .k direction tree12
private def tree59 : Tree := .k direction tree13
private def tree60 : Tree := .k direction tree14
private def tree61 : Tree := .k direction tree15
private def tree62 : Tree := .k direction tree16
private def tree63 : Tree := .k direction tree17
private def tree64 : Tree := .k direction tree18
private def tree65 : Tree := .k direction tree19
private def tree66 : Tree := .k direction tree20
private def tree67 : Tree := .k direction tree21
private def tree68 : Tree := .k direction tree22
private def tree69 : Tree := .k direction tree23
private def tree70 : Tree := .k direction tree24
private def tree71 : Tree := .k direction tree25
private def tree72 : Tree := .k direction tree26
private def tree73 : Tree := .k tree1 tree4
private def tree74 : Tree := .k tree1 tree5
private def tree75 : Tree := .k tree1 tree6
private def tree76 : Tree := .k tree1 tree7
private def tree77 : Tree := .k tree1 tree8
private def tree78 : Tree := .k tree1 tree9
private def tree79 : Tree := .k tree2 tree2
private def tree80 : Tree := .k tree3 tree2
private def tree81 : Tree := .k tree3 tree3

private def force2 (negative : Bool) : TimePolynomial :=
  [⟨tree1, 0, withSign negative (-1)⟩]

private def path2 (negative : Bool) : TimePolynomial := dirichlet (force2 negative)

private def force3 (negative : Bool) : TimePolynomial :=
  [⟨tree2, 1, withSign negative (-1)⟩, ⟨tree3, 1, 2⟩]

private def path3 (negative : Bool) : TimePolynomial := dirichlet (force3 negative)

private def force4 (negative : Bool) : TimePolynomial :=
  [⟨tree4, 2, withSign negative (-1/2)⟩, ⟨tree5, 2, 1/2⟩, ⟨tree5, 0, -1/2⟩,
    ⟨tree6, 2, 2⟩, ⟨tree7, 2, 1⟩, ⟨tree7, 0, -1/3⟩,
    ⟨tree8, 2, withSign negative (-2)⟩, ⟨tree8, 0, withSign negative (2/3)⟩, ⟨tree9, 2, withSign negative (-1)⟩]

private def path4 (negative : Bool) : TimePolynomial := dirichlet (force4 negative)

private def force5 (negative : Bool) : TimePolynomial :=
  [⟨tree10, 3, withSign negative (-1/6)⟩, ⟨tree11, 3, 1/2⟩, ⟨tree11, 1, -1/2⟩,
    ⟨tree12, 3, 1⟩, ⟨tree13, 3, 1/6⟩, ⟨tree13, 1, -1/6⟩,
    ⟨tree14, 3, withSign negative (-1/3)⟩, ⟨tree14, 1, withSign negative (1/3)⟩, ⟨tree15, 3, withSign negative (-1)⟩,
    ⟨tree15, 1, withSign negative (1)⟩, ⟨tree16, 3, 1⟩, ⟨tree16, 1, -1/3⟩,
    ⟨tree17, 3, withSign negative (-2)⟩, ⟨tree17, 1, withSign negative (2/3)⟩, ⟨tree18, 3, withSign negative (-1)⟩,
    ⟨tree19, 3, 1/3⟩, ⟨tree20, 3, withSign negative (-1/3)⟩, ⟨tree20, 1, withSign negative (1)⟩,
    ⟨tree21, 3, withSign negative (-4/3)⟩, ⟨tree22, 3, withSign negative (-2/3)⟩, ⟨tree22, 1, withSign negative (2/3)⟩,
    ⟨tree23, 3, 4/3⟩, ⟨tree23, 1, -4/3⟩, ⟨tree24, 3, 2/3⟩,
    ⟨tree25, 3, withSign negative (-1)⟩, ⟨tree25, 1, withSign negative (1/3)⟩, ⟨tree26, 3, 2⟩,
    ⟨tree26, 1, -2/3⟩]

private def path5 (negative : Bool) : TimePolynomial := dirichlet (force5 negative)

private def force6 (negative : Bool) : TimePolynomial :=
  [⟨tree27, 4, withSign negative (-1/24)⟩, ⟨tree28, 4, 1/4⟩, ⟨tree28, 2, -1/4⟩,
    ⟨tree29, 4, 1/3⟩, ⟨tree30, 4, 1/6⟩, ⟨tree30, 2, -1/6⟩,
    ⟨tree31, 4, withSign negative (-1/3)⟩, ⟨tree31, 2, withSign negative (1/3)⟩, ⟨tree32, 4, withSign negative (-1/8)⟩,
    ⟨tree32, 2, withSign negative (1/4)⟩, ⟨tree32, 0, withSign negative (-1/8)⟩, ⟨tree33, 4, withSign negative (-1)⟩,
    ⟨tree33, 2, withSign negative (1)⟩, ⟨tree34, 4, 1/2⟩, ⟨tree34, 2, -1/6⟩,
    ⟨tree35, 4, withSign negative (-1)⟩, ⟨tree35, 2, withSign negative (1/3)⟩, ⟨tree36, 4, withSign negative (-1/2)⟩,
    ⟨tree37, 4, 1/24⟩, ⟨tree37, 0, -1/24⟩, ⟨tree38, 4, withSign negative (-1/24)⟩,
    ⟨tree38, 2, withSign negative (1/4)⟩, ⟨tree38, 0, withSign negative (-5/24)⟩, ⟨tree39, 4, withSign negative (-1/6)⟩,
    ⟨tree39, 0, withSign negative (1/6)⟩, ⟨tree40, 4, withSign negative (-1/12)⟩, ⟨tree40, 2, withSign negative (1/6)⟩,
    ⟨tree40, 0, withSign negative (-1/12)⟩, ⟨tree41, 4, 1/6⟩, ⟨tree41, 2, -1/3⟩,
    ⟨tree41, 0, 1/6⟩, ⟨tree42, 4, 1/12⟩, ⟨tree42, 0, -1/12⟩,
    ⟨tree43, 4, withSign negative (-1/3)⟩, ⟨tree43, 2, withSign negative (1/3)⟩, ⟨tree44, 4, 2/3⟩,
    ⟨tree44, 2, -2/3⟩, ⟨tree45, 4, withSign negative (-1/2)⟩, ⟨tree45, 2, withSign negative (2/3)⟩,
    ⟨tree46, 4, 1⟩, ⟨tree46, 2, -4/3⟩, ⟨tree45, 0, withSign negative (-1/6)⟩,
    ⟨tree46, 0, 1/3⟩, ⟨tree47, 4, 1/2⟩, ⟨tree47, 2, -1/2⟩,
    ⟨tree48, 4, 1/3⟩, ⟨tree49, 4, withSign negative (-1/3)⟩, ⟨tree49, 2, withSign negative (1)⟩,
    ⟨tree50, 4, withSign negative (-4/3)⟩, ⟨tree51, 4, withSign negative (-2/3)⟩, ⟨tree51, 2, withSign negative (2/3)⟩,
    ⟨tree52, 4, 4/3⟩, ⟨tree52, 2, -4/3⟩, ⟨tree53, 4, 2/3⟩,
    ⟨tree54, 4, withSign negative (-1)⟩, ⟨tree54, 2, withSign negative (1/3)⟩, ⟨tree55, 4, 2⟩,
    ⟨tree55, 2, -2/3⟩, ⟨tree56, 4, 1/12⟩, ⟨tree56, 0, -1/60⟩,
    ⟨tree57, 4, withSign negative (-1/4)⟩, ⟨tree57, 2, withSign negative (1/2)⟩, ⟨tree57, 0, withSign negative (-7/60)⟩,
    ⟨tree58, 4, withSign negative (-1/2)⟩, ⟨tree58, 0, withSign negative (1/10)⟩, ⟨tree59, 4, withSign negative (-1/12)⟩,
    ⟨tree59, 2, withSign negative (1/6)⟩, ⟨tree59, 0, withSign negative (-7/180)⟩, ⟨tree60, 4, 1/6⟩,
    ⟨tree60, 2, -1/3⟩, ⟨tree60, 0, 7/90⟩, ⟨tree61, 4, 1/2⟩,
    ⟨tree61, 2, -1⟩, ⟨tree61, 0, 7/30⟩, ⟨tree62, 4, withSign negative (-1/2)⟩,
    ⟨tree62, 2, withSign negative (1/3)⟩, ⟨tree62, 0, withSign negative (-1/90)⟩, ⟨tree63, 4, 1⟩,
    ⟨tree63, 2, -2/3⟩, ⟨tree63, 0, 1/45⟩, ⟨tree64, 4, 1/2⟩,
    ⟨tree64, 0, -1/10⟩, ⟨tree65, 4, withSign negative (-1/6)⟩, ⟨tree65, 0, withSign negative (1/30)⟩,
    ⟨tree66, 4, 1/6⟩, ⟨tree66, 2, -1⟩, ⟨tree66, 0, 3/10⟩,
    ⟨tree67, 4, 2/3⟩, ⟨tree67, 0, -2/15⟩, ⟨tree68, 4, 1/3⟩,
    ⟨tree68, 2, -2/3⟩, ⟨tree68, 0, 7/45⟩, ⟨tree69, 4, withSign negative (-2/3)⟩,
    ⟨tree69, 2, withSign negative (4/3)⟩, ⟨tree69, 0, withSign negative (-14/45)⟩, ⟨tree70, 4, withSign negative (-1/3)⟩,
    ⟨tree70, 0, withSign negative (1/15)⟩, ⟨tree71, 4, 1/2⟩, ⟨tree71, 2, -1/3⟩,
    ⟨tree71, 0, 1/90⟩, ⟨tree72, 4, withSign negative (-1)⟩, ⟨tree72, 2, withSign negative (2/3)⟩,
    ⟨tree72, 0, withSign negative (-1/45)⟩, ⟨tree73, 4, withSign negative (-1/3)⟩, ⟨tree74, 4, 1/3⟩,
    ⟨tree74, 2, -1⟩, ⟨tree75, 4, 4/3⟩, ⟨tree76, 4, 2/3⟩,
    ⟨tree76, 2, -2/3⟩, ⟨tree77, 4, withSign negative (-4/3)⟩, ⟨tree77, 2, withSign negative (4/3)⟩,
    ⟨tree78, 4, withSign negative (-2/3)⟩, ⟨tree79, 4, withSign negative (-1/4)⟩, ⟨tree79, 2, withSign negative (1/6)⟩,
    ⟨tree80, 4, 1⟩, ⟨tree80, 2, -2/3⟩, ⟨tree79, 0, withSign negative (-1/36)⟩,
    ⟨tree80, 0, 1/9⟩, ⟨tree81, 4, withSign negative (-1)⟩, ⟨tree81, 2, withSign negative (2/3)⟩,
    ⟨tree81, 0, withSign negative (-1/9)⟩]

private def path6 (negative : Bool) : TimePolynomial := dirichlet (force6 negative)

private def paths (negative : Bool) : List TimePolynomial :=
  [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative, path6 negative]

private theorem force2_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩]] 2 = force2 negative := by
  cases negative <;> decide +kernel

private theorem integrate2 (negative : Bool) : dirichlet (force2 negative) = path2 negative := rfl

private theorem step2 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩]] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩]] 2)] =
      [[], [⟨direction, 1, 1⟩], path2 negative] := by
  rw [force2_prefix, integrate2]
  simp only [List.cons_append, List.nil_append]

private theorem force3_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative] 3 = force3 negative := by
  cases negative <;> decide +kernel

private theorem integrate3 (negative : Bool) : dirichlet (force3 negative) = path3 negative := rfl

private theorem step3 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative] 3)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] := by
  rw [force3_prefix, integrate3]
  simp only [List.cons_append, List.nil_append]

private theorem force4_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] 4 = force4 negative := by
  cases negative <;> decide +kernel

private theorem integrate4 (negative : Bool) : dirichlet (force4 negative) = path4 negative := rfl

private theorem step4 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] 4)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] := by
  rw [force4_prefix, integrate4]
  simp only [List.cons_append, List.nil_append]

private theorem force5_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] 5 = force5 negative := by
  cases negative <;> decide +kernel

private theorem integrate5 (negative : Bool) : dirichlet (force5 negative) = path5 negative := rfl

private theorem step5 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] 5)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] := by
  rw [force5_prefix, integrate5]
  simp only [List.cons_append, List.nil_append]

private theorem force6_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] 6 = force6 negative := by
  cases negative <;> decide +kernel

private theorem integrate6 (negative : Bool) : dirichlet (force6 negative) = path6 negative := rfl

private theorem step6 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] 6)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative, path6 negative] := by
  rw [force6_prefix, integrate6]
  simp only [List.cons_append, List.nil_append]

private theorem paths_checked (negative : Bool) : signedPaths (withSign negative 1) = paths negative := by
  unfold signedPaths paths
  rw [List.foldl_cons, step2, List.foldl_cons, step3, List.foldl_cons, step4, List.foldl_cons, step5, List.foldl_cons, step6]
  rfl

private theorem lookup_after_prefix {α : Type} (beforeList suffix : List α) (value fallback : α) :
    ((beforeList ++ value :: suffix)[beforeList.length]?).getD fallback = value := by
  induction beforeList with
  | nil => rfl
  | cons a l ih =>
    simpa only [List.cons_append, List.length_cons, List.getElem?_cons_succ] using ih

private def boundaryTest (negative : Bool) (n : ℕ) : Bool :=
  let p := (paths negative)[n]?.getD []
  same (differentiate (differentiate p)) (forcing (withSign negative 1) (paths negative) n) &&
    same (atTime p (-1)) [] && same (atTime p 1) []

private theorem force2_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 2 = force2 negative := by
  cases negative <;> decide +kernel

private theorem boundary2 (negative : Bool) : boundaryTest negative 2 = true := by
  have hindex : ((paths negative)[2]?).getD [] = path2 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩]]
      [path3 negative, path4 negative, path5 negative, path6 negative] (path2 negative) []
  simp only [boundaryTest, hindex]
  rw [force2_full]
  simp only [Bool.and_eq_true]
  constructor
  · constructor <;> cases negative <;> decide +kernel
  · cases negative <;> decide +kernel

private theorem force3_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 3 = force3 negative := by
  cases negative <;> decide +kernel

private theorem boundary3 (negative : Bool) : boundaryTest negative 3 = true := by
  have hindex : ((paths negative)[3]?).getD [] = path3 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative]
      [path4 negative, path5 negative, path6 negative] (path3 negative) []
  simp only [boundaryTest, hindex]
  rw [force3_full]
  simp only [Bool.and_eq_true]
  constructor
  · constructor <;> cases negative <;> decide +kernel
  · cases negative <;> decide +kernel

private theorem force4_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 4 = force4 negative := by
  cases negative <;> decide +kernel

private theorem boundary4 (negative : Bool) : boundaryTest negative 4 = true := by
  have hindex : ((paths negative)[4]?).getD [] = path4 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative]
      [path5 negative, path6 negative] (path4 negative) []
  simp only [boundaryTest, hindex]
  rw [force4_full]
  simp only [Bool.and_eq_true]
  constructor
  · constructor <;> cases negative <;> decide +kernel
  · cases negative <;> decide +kernel

private theorem force5_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 5 = force5 negative := by
  cases negative <;> decide +kernel

private theorem boundary5 (negative : Bool) : boundaryTest negative 5 = true := by
  have hindex : ((paths negative)[5]?).getD [] = path5 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative, path4 negative]
      [path6 negative] (path5 negative) []
  simp only [boundaryTest, hindex]
  rw [force5_full]
  simp only [Bool.and_eq_true]
  constructor
  · constructor <;> cases negative <;> decide +kernel
  · cases negative <;> decide +kernel

private theorem force6_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 6 = force6 negative := by
  cases negative <;> decide +kernel

private theorem boundary6 (negative : Bool) : boundaryTest negative 6 = true := by
  have hindex : ((paths negative)[6]?).getD [] = path6 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative, path4 negative, path5 negative]
      [] (path6 negative) []
  simp only [boundaryTest, hindex]
  rw [force6_full]
  simp only [Bool.and_eq_true]
  constructor
  · constructor <;> cases negative <;> decide +kernel
  · cases negative <;> decide +kernel

private theorem boundaries (negative : Bool) : boundaryEquations (withSign negative 1) = true := by
  unfold boundaryEquations
  rw [paths_checked]
  change [2, 3, 4, 5, 6].all (boundaryTest negative) = true
  simp only [List.all_cons, List.all_nil, boundary2, boundary3, boundary4, boundary5, boundary6, Bool.and_self]

theorem positiveBoundary : boundaryEquations 1 = true := boundaries false
theorem negativeBoundary : boundaryEquations (-1) = true := boundaries true

theorem quarticCoefficient : same (midpointCoefficient 4) quartic = true := by
  have hp : signedPaths 1 = paths false := paths_checked false
  have hm : signedPaths (-1) = paths true := paths_checked true
  rw [midpointCoefficient, hp, hm]
  decide +kernel

theorem sixthCoefficient : same (midpointCoefficient 6) (affineSixth ++ higherSixth) = true := by
  have hp : signedPaths 1 = paths false := paths_checked false
  have hm : signedPaths (-1) = paths true := paths_checked true
  rw [midpointCoefficient, hp, hm]
  decide +kernel

end EuclideanMidpointRigidity.Jet.DirichletTables

#print axioms EuclideanMidpointRigidity.Jet.DirichletTables.positiveBoundary
#print axioms EuclideanMidpointRigidity.Jet.DirichletTables.negativeBoundary
#print axioms EuclideanMidpointRigidity.Jet.DirichletTables.quarticCoefficient
#print axioms EuclideanMidpointRigidity.Jet.DirichletTables.sixthCoefficient
