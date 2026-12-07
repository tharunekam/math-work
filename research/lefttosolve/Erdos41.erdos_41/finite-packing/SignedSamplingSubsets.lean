module
prelude
public import SignedSamplingPositivity
public import Init.Data.List.Int.Sum

@[expose] public section
namespace Erdos41.SignedSamplingSubsets
open SignedSamplingRecurrence SignedSamplingPositivity

def orderings : Nat → Int | 0 => 1 | r+1 => (r+1:Int)*orderings r

/-- List the signed products of all choices of r distinct positions. Equal
products occurring at different coordinate subsets are counted separately. -/
def subsetProducts : List Bool → Nat → List Int
  | [],0 => [1]
  | [],_+1 => []
  | _::_,0 => [1]
  | a::xs,r+1 => subsetProducts xs (r+1) ++ (subsetProducts xs r).map (sign a * ·)

private theorem scale (xs : List Int) (c : Int) : (xs.map (c*·)).sum=c*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

theorem counts (xs : List Bool) (r : Nat) : products xs r=orderings r*(subsetProducts xs r).sum := by
  induction xs generalizing r with
  | nil => cases r <;> simp [products,orderings,subsetProducts]
  | cons a xs ih =>
    cases r with
    | zero => simp [products,orderings,subsetProducts]
    | succ r =>
      simp only [products,subsetProducts,List.sum_append_int,scale,ih,orderings,Int.mul_add]
      grind

theorem positive_empirical_sum (xs : List Bool) (r : Nat) (pp : 0≤bias xs)
    (wide : 4*(r:Int)*(xs.length:Int)≤bias xs*bias xs) :
    (bias xs)^r≤(2:Int)^r*orderings r*(subsetProducts xs r).sum := by
  have h := growth xs pp r wide
  simpa only [counts,Int.mul_assoc] using h

end Erdos41.SignedSamplingSubsets
#print axioms Erdos41.SignedSamplingSubsets.counts
#print axioms Erdos41.SignedSamplingSubsets.positive_empirical_sum
