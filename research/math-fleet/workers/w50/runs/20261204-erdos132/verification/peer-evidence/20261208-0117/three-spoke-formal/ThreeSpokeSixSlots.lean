import QuadMetric
import ThreeSpokeIndex

namespace Erdos132.ThreeSpokeSixSlots
open Erdos132.PlanarGram Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles

def scale (quadratic : Bool) : ℕ := if quadratic then 2 else 4

def colour (quadratic : Bool) (i : Fin 3) : K :=
  if quadratic then (if i=0 then low else if i=1 then 1 else high)
  else (if i=0 then 1 else if i=1 then 3 else 7)

def five (q : Bool) : List K :=
  [colour q 0,colour q 1,colour q 2,(scale q:K),3*(scale q:K)]

def side (h : Shape) (q : Bool) : K := (scale q:K)*(h.r:K)
def endSide (h : Shape) (q : Bool) : K := (scale q:K)*(h.third:K)
def cross (h : Shape) (q : Bool) : K := 2*side h q-endSide h q
def det (h : Shape) (q : Bool) : K := 4*(side h q)^2-(cross h q)^2
def form (h : Shape) (q : Bool) (u v : K) :=
  side h q*u^2-cross h q*u*v+side h q*v^2
def U (h : Shape) (q : Bool) (p : Code) := colour q p.1+side h q-colour q p.2.1
def V (h : Shape) (q : Bool) (p : Code) := colour q p.1+side h q-colour q p.2.2

def eligible (h : Shape) (q : Bool) (p : Code) : Bool :=
  decide (form h q (U h q p) (V h q p)=det h q*colour q p.1)
def adjacent (h : Shape) (q : Bool) (p z : Code) : Bool :=
  (five q).any fun d=>decide (form h q (U h q p-U h q z) (V h q p-V h q z)=det h q*d)

private def slots (h : Shape) (q : Bool) : List (List ℕ) :=
  match h,q with
  | .equilateral,false => [[1],[3],[5,21],[7,19],[9],[11,15]]
  | .equilateral,true => [[4],[10],[12],[14],[16],[22]]
  | .narrow,false => [[2],[4],[6],[8],[11],[15]]
  | .narrow,true => [[11],[15]]
  | .wide,_ => []

def bucket (h : Shape) (q : Bool) (p : Code) : Fin 6 :=
  let i := (slots h q).findIdx (fun s=>s.contains (ThreeSpokeScreen.index p))
  ⟨i%6,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem slot_check (h : Shape) (q : Bool) :
    ∀p z : Code, eligible h q p=true → eligible h q z=true → adjacent h q p z=true →
      bucket h q p≠bucket h q z := by
  cases h <;> cases q <;> decide

#print axioms slot_check
end Erdos132.ThreeSpokeSixSlots
