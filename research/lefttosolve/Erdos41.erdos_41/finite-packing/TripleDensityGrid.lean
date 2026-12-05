module
prelude
public import Init

@[expose] public section
namespace Erdos41.TripleDensityGrid

/-- Lower integer parts of 1000 times the cube roots, before and after
adding 18. The pair at index 7(i−1)+(j−1) is checked against i³+j³. -/
def bounds : List (Nat × Nat) := [(1259,2714),(2080,3000),(3036,3583),(4020,4362),(5013,5241),(6009,6171),(7006,7126),(2080,3000),(2519,3239),(3271,3756),(4160,4481),(5104,5325),(6073,6231),(7054,7172),(3036,3583),(3271,3756),(3779,4160),(4497,4776),(5336,5539),(6240,6390),(7179,7293),(4020,4362),(4160,4481),(4497,4776),(5039,5265),(5738,5915),(6542,6679),(7410,7518),(5013,5241),(5104,5325),(5336,5539),(5738,5915),(6299,6447),(6986,7107),(7763,7862),(6009,6171),(6073,6231),(6240,6390),(6542,6679),(6986,7107),(7559,7663),(8237,8325),(7006,7126),(7054,7172),(7179,7293),(7410,7518),(7763,7862),(8237,8325),(8819,8895)]

def floors (a n : Nat) : Bool := decide (a^3≤10^9*n ∧ 10^9*n<(a+1)^3)

def checked : Bool := (List.range 49).all fun k =>
  let i:=k/7+1
  let j:=k%7+1
  let v:=bounds[k]?.getD (0,0)
  floors v.1 (i^3+j^3) && floors v.2 (i^3+j^3+18) && decide (75≤v.2-v.1-1)

/-- All 49 interval lower estimates and the exact integer comparison
which contradicts signed capacity under the deficit assumption. -/
theorem certificate : bounds.length=49 ∧ checked=true ∧
    (bounds.map (fun v=>v.2-v.1-1)).sum=13257 ∧
    9000<75*220 ∧
    8*1980^2*9000*220<567*211^2*(13257*220-49*9000) := by decide +kernel

end Erdos41.TripleDensityGrid
#print axioms Erdos41.TripleDensityGrid.certificate
