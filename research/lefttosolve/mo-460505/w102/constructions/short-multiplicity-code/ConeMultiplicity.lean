prelude
import Init.Omega

namespace ConeMultiplicity

/-- The number of cone points seen by one selected host. -/
structure HostSection where
  containsVertex : Bool
  conePoints : Nat

def incidences : List HostSection → Nat
  | [] => 0
  | h :: hs => h.conePoints + incidences hs

def throughVertex : List HostSection → Nat
  | [] => 0
  | h :: hs => (if h.containsVertex then 1 else 0) + throughVertex hs

/-- A plane missing the vertex has a plane image, while a plane through it
has a line image and three preimages on each of its projective rays. -/
def validSlice (h : HostSection) : Prop :=
  h.conePoints ≤ if h.containsVertex then 6 else 4

theorem sum_bound (hs : List HostSection) (valid : ∀ h, h ∈ hs → validSlice h) :
    incidences hs ≤ 4 * hs.length + 2 * throughVertex hs := by
  induction hs with
  | nil => simp [incidences, throughVertex]
  | cons h tail ih =>
    have headBound := valid h (List.Mem.head _)
    have tailBound := ih (fun k hk => valid k (List.Mem.tail h hk))
    cases hv : h.containsVertex <;>
      simp [validSlice, hv] at headBound <;>
      simp [incidences, throughVertex, hv] <;> omega

theorem cap_cone_capacity (hs : List HostSection) (b w t : Nat)
    (valid : ∀ h, h ∈ hs → validSlice h) (hostCount : hs.length = 109)
    (vertexDegree : throughVertex hs = 1 + 3*t)
    (incidenceCount : incidences hs = 3*b + 3*w) :
    w+b ≤ 146+2*t := by
  have bound := sum_bound hs valid
  omega

theorem weight_outside_cone (b w t u : Nat)
    (capacity : w+b ≤ 146+2*t) (total : w+t+u = 108) :
    b ≤ 38+3*t+u := by omega

theorem hill_cone_deficit (t u : Nat) (bound : 56 ≤ 38+3*t+u) :
    18 ≤ 3*t+u := by omega

theorem no_projection_from_ordinary (b : Nat)
    (imageCount : 112 ≤ 2*b) (capacity : b ≤ 38) : False := by omega

theorem no_projection_from_short (b t : Nat)
    (imageCount : 111 ≤ b) (maxWeight : t ≤ 12)
    (capacity : b ≤ 38+3*t) : False := by omega

/-- Aggregate small hyperplanes of a Hill 56-cap. Each cap point lies on
11 of them and each complementary quotient point lies on 20. -/
theorem hill_small_hyperplanes (small large : Nat)
    (total : small+large=364) (flags : 11*small+20*large=56*121) :
    small=56 := by omega

theorem hill_small_hyperplanes_at_member (small large : Nat)
    (total : small+large=121) (flags : 11*small+20*large=121+55*40) :
    small=11 := by omega

theorem hill_small_hyperplanes_at_nonmember (small large : Nat)
    (total : small+large=121) (flags : 11*small+20*large=56*40) :
    small=20 := by omega

/-- The parameter r is 3^(e-1) for a vector subspace of rank e. The four
host counts distinguish its intersection dimensions in descending order. -/
theorem general_center (r m a b c d t w u : Int)
    (allHosts : a+b+c+d=109)
    (centerIncidences : 2*(13*a+4*b+c)=3*r-1+6*t)
    (coneIncidences : 3*(r*m)+3*w ≤ 4*d+6*c+9*b)
    (totalWeight : t+w+u=108) :
    r*m + 10*a + b ≤ u+3*t+37+r := by omega

end ConeMultiplicity
