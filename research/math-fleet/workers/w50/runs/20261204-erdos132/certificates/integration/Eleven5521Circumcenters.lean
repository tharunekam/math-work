import NineCoreSpectra
import Mathlib.Data.Finset.Sort

namespace Erdos132.ElevenRoot5521
open Finset Erdos132.NineRhombus (Site key)
open Erdos132.NineCoreSpectra (root5521)
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def coeff : ℕ → ℤ
  | 0 => 7
  | 1 => 3
  | 2 => 1
  | 3 => 4
  | _ => 0

def side (i j : Site) : ℤ := coeff (key root5521 i j)
def G (i j k : Site) : ℤ :=
  4*side i j*side i k-(side i j+side i k-side j k)^2

/-- Numerator of the squared distance from a triple's radius-7 center to
a fourth anchor. All quantities are in the normalized squared metric. -/
def N (i j k q : Site) : ℤ :=
  let a := side i j
  let c := side i k
  let t := a+c-side j k
  let y := side i q
  G i j k*(7+y)-c*(2*a-t)*(a+y-side j q)-a*(2*c-t)*(c+y-side k q)

def radiusTest (i j k : Site) : Bool :=
  let a := side i j
  let b := side j k
  let c := side i k
  decide (7*(2*a*b+2*a*c+2*b*c-a^2-b^2-c^2)=a*b*c)

/-- The 12 surviving radius-7 triples are either centered at an existing
site or force two distinct spokes longer than every old core distance. -/
theorem alternatives : ∀i j k : Site,i<j → j<k → radiusTest i j k=true →
    0<G i j k ∧ ((∃q : Site,N i j k q=0) ∨ (∃q r : Site,
       7*G i j k<N i j k q ∧ 7*G i j k<N i j k r ∧ N i j k q≠N i j k r)) := by
  decide +kernel

theorem card_le_two (s : Finset Site)
    (no : ∀i∈s,∀j∈s,∀k∈s,i<j → j<k → False) : s.card≤2 := by
  by_contra! big
  let asc := s.orderEmbOfFin rfl
  let v (i : Fin 3) : Fin s.card := ⟨i.val,by have := i.isLt; omega⟩
  have inc (i j : Fin 3) (h : i<j) : asc (v i)<asc (v j) :=
    asc.strictMono (show v i<v j from h)
  have member (i : Fin 3) : asc (v i)∈s := s.orderEmbOfFin_mem rfl (v i)
  exact no _ (member 0) _ (member 1) _ (member 2) (inc 0 1 (by decide)) (inc 1 2 (by decide))

end Erdos132.ElevenRoot5521
#print axioms Erdos132.ElevenRoot5521.alternatives
#print axioms Erdos132.ElevenRoot5521.card_le_two
