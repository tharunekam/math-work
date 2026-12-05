import FourBallKernels

namespace VegaFourBall
abbrev Profile := R → V → Int

def edges : List (V × V) := [(0,2),(0,3),(0,5),(0,8),(1,3),(1,4),(1,5),(1,8),(2,0),(2,4),(2,6),(2,9),(3,0),(3,1),(3,6),(3,9),(4,1),(4,2),(4,7),(4,10),(5,0),(5,1),(5,6),(5,10),(5,11),(6,2),(6,3),(6,5),(6,7),(6,12),(7,4),(7,6),(7,8),(7,11),(8,0),(8,1),(8,7),(8,9),(8,12),(9,2),(9,3),(9,8),(9,10),(9,11),(10,4),(10,5),(10,9),(10,12),(11,5),(11,7),(11,9),(11,12),(12,6),(12,8),(12,10),(12,11)]
theorem exact_edges : edges = ((List.finRange 13).flatMap (fun i =>
    (List.finRange 13).map (fun j => (i,j)))).filter (fun e => Vega13Colors.edge13 e.1 e.2) := by decide

def sigma {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
private theorem sigma_add {α : Type} (xs : List α) (f g : α → Int) :
    sigma xs (fun x => f x + g x) = sigma xs f + sigma xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a + g a) + sigma xs (fun x => f x + g x) = (f a + sigma xs f) + (g a + sigma xs g)
    rw [ih]; omega
private theorem sigma_sub {α : Type} (xs : List α) (f g : α → Int) :
    sigma xs (fun x => f x - g x) = sigma xs f - sigma xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a - g a) + sigma xs (fun x => f x - g x) = (f a + sigma xs f) - (g a + sigma xs g)
    rw [ih]; omega

/-- Sum of ordered mixed edge costs over the four independent choices of selector. -/
def total (x y : Profile) := sigma (List.finRange 4) fun r =>
  sigma edges fun e => x r e.1 * y r e.2
def changed (f g h : Profile) : Profile := fun r v => f r v + g r v - h r v
private theorem change_left (f g h y : Profile) :
    total (changed f g h) y = total f y + total g y - total h y := by
  simp only [total, changed, Int.sub_mul, Int.add_mul, sigma_sub, sigma_add]
private theorem change_right (x f g h : Profile) :
    total x (changed f g h) = total x f + total x g - total x h := by
  simp only [total, changed, Int.mul_sub, Int.mul_add, sigma_sub, sigma_add]

def hit (x i : V) : Int := if x=i then 1 else 0
def direction (i : V) : Profile := fun r x =>
  if contains r i then hit x i - hit x (pivot r) else 0
def allocation (i j : V) := changed center (direction i) (direction j)
def generator (i j k : V) : Int := 2 + hit k i - hit k j

set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
private theorem center_total : total center center = 96 := by decide
private theorem derivatives : ∀ i : V,
    total (direction i) center = slope i ∧ total center (direction i) = slope i := by decide
private theorem slope_left (i : V) : total (direction i) center = slope i := (derivatives i).1
private theorem slope_right (i : V) : total center (direction i) = slope i := (derivatives i).2
private theorem second_derivatives : ∀ i k : V,
    total (direction i) (direction k) = coeff i k := by decide

theorem original_mixed_bound (i j k l : V) :
    total (allocation i j) (allocation k l) ≤ 104 := by
  simp only [allocation, change_left, change_right, center_total, second_derivatives,
    slope_left, slope_right]
  have h := mixed_bound i j k l
  omega

private theorem center_mass : ∀ r : R, sigma (List.finRange 13) (center r) = 13 := by decide
private theorem direction_mass : ∀ (i : V) (r : R),
    sigma (List.finRange 13) (direction i r) = 0 := by decide

theorem allocation_mass (i j : V) (r : R) : sigma (List.finRange 13) (allocation i j r) = 13 := by
  change sigma (List.finRange 13) (fun x => center r x + direction i r x - direction j r x) = 13
  rw [sigma_sub (List.finRange 13) (fun x => center r x + direction i r x) (direction j r),
    sigma_add (List.finRange 13) (center r) (direction i r)]
  simp only [center_mass, direction_mass, Int.add_zero, Int.sub_zero]

theorem allocation_fits : ∀ (i j : V) (r : R) (k : V),
    0 ≤ allocation i j r k ∧ allocation i j r k ≤ generator i j k := by decide

end VegaFourBall
#print axioms VegaFourBall.exact_edges
#print axioms VegaFourBall.original_mixed_bound
#print axioms VegaFourBall.allocation_mass
#print axioms VegaFourBall.allocation_fits
