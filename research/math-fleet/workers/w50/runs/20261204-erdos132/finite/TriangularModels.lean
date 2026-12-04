import Std

/-! Squared-distance multiplicities for the triangular-lattice configurations
in Wei's and Szöllősi–Östergård's classifications. Q(u,v) is the squared
Euclidean norm in a unit basis whose two vectors meet at 60 degrees. -/
namespace Erdos132.TriangularModels

abbrev Point := Int × Int

def normSq (p : Point) : Int := p.1 * p.1 + p.1 * p.2 + p.2 * p.2

def distSq (p q : Point) : Int := normSq (p.1-q.1,p.2-q.2)

/-- Each unordered pair of list positions appears exactly once. -/
def distances : List Point → List Int
  | [] => []
  | p :: ps => ps.map (distSq p) ++ distances ps

def triangular : List Point :=
  [(1,0),(2,0),(3,0),(0,1),(1,1),(2,1),(3,1),
   (0,2),(1,2),(2,2),(0,3),(1,3)]

def hexagram : List Point :=
  [(-2,1),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-1),(0,0),
   (0,1),(1,-2),(1,-1),(1,0),(1,1),(2,-1)]

def counts (ps : List Point) (qs : List Int) : List Nat :=
  qs.map (fun q => (distances ps).count q)

theorem triangular_counts :
    triangular.Nodup ∧ triangular.length = 12 ∧
    counts triangular [1,3,4,7,9] = [24,15,12,12,3] := by decide

/-- For each of the twelve point deletions, squared distances four and nine
remain rare, while squared distance one appears strictly more than 13 times. -/
theorem triangular_deletions :
    triangular.all (fun p =>
      let ds := distances (triangular.erase p)
      ds.count 4 == 10 && (ds.count 9 == 2 || ds.count 9 == 3) &&
      decide (18 ≤ ds.count 1)) = true := by decide

theorem hexagram_counts :
    hexagram.Nodup ∧ hexagram.length = 13 ∧
    counts hexagram [1,3,4,7,9,12] = [24,18,15,12,6,3] := by decide

end Erdos132.TriangularModels

#print axioms Erdos132.TriangularModels.triangular_counts
#print axioms Erdos132.TriangularModels.triangular_deletions
#print axioms Erdos132.TriangularModels.hexagram_counts
