prelude
import Init.Omega
import Init.Data.Int.Lemmas
import Init.Data.List.Basic

namespace FleetHelpers.SquarePolar

/-- Four-cycle rectangle coordinates. The first coordinate homogenizes the threshold. -/
structure Vec where
  t : Int
  a : Int
  b : Int
  c : Int
  d : Int


def plus (u v : Vec) : Vec := ⟨u.t+v.t,u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def scale (k : Int) (u : Vec) : Vec := ⟨k*u.t,k*u.a,k*u.b,k*u.c,k*u.d⟩
def cell (low : Bool) (u : Vec) : Int := if low then u.t-u.a-u.b-u.c-u.d else 0

def raw (censor : Int) (low : Bool) (u v w : Vec) : Int :=
  3*(u.a*(v.t-v.b)*(w.t-w.b) + u.b*(v.t-v.c)*(w.t-w.c) +
    u.c*(v.t-v.d)*(w.t-w.d) + u.d*(v.t-v.a)*(w.t-w.a)) +
  censor*u.a*v.b*w.d - u.t*v.t*w.t + cell low u*cell low v*cell low w

def polar (k : Int) (low : Bool) (u v w : Vec) : Int :=
  raw k low u v w + raw k low v w u + raw k low w u v +
  raw k low w v u + raw k low v u w + raw k low u w v

theorem diagonal (k : Int) (low : Bool) (u : Vec) : polar k low u u u = 6*raw k low u u u := by
  unfold polar
  omega

theorem cell_add (low : Bool) (u v : Vec) : cell low (plus u v) = cell low u + cell low v := by
  cases low <;> simp [cell,plus] <;> omega

theorem cell_scale (low : Bool) (k : Int) (u : Vec) : cell low (scale k u) = k*cell low u := by
  cases low <;> simp [cell,scale,Int.mul_sub]

theorem raw_add1 (k : Int) (low : Bool) (u u' v w : Vec) :
    raw k low (plus u u') v w = raw k low u v w + raw k low u' v w := by
  simp only [raw,cell_add]
  simp only [plus,Int.mul_add,Int.add_mul]
  omega

theorem raw_add2 (k : Int) (low : Bool) (u v v' w : Vec) :
    raw k low u (plus v v') w = raw k low u v w + raw k low u v' w := by
  have diff (a b c d : Int) : (a+b)-(c+d)=(a-c)+(b-d) := by omega
  simp only [raw,cell_add]
  simp only [plus,diff,Int.mul_add,Int.add_mul]
  omega

theorem raw_add3 (k : Int) (low : Bool) (u v w w' : Vec) :
    raw k low u v (plus w w') = raw k low u v w + raw k low u v w' := by
  have diff (a b c d : Int) : (a+b)-(c+d)=(a-c)+(b-d) := by omega
  simp only [raw,cell_add]
  simp only [plus,diff,Int.mul_add]
  omega

theorem sym12 (k : Int) (l : Bool) (u v w : Vec) : polar k l v u w=polar k l u v w := by
  unfold polar
  omega

theorem sym23 (k : Int) (l : Bool) (u v w : Vec) : polar k l u w v=polar k l u v w := by
  unfold polar
  omega

theorem add_left (k : Int) (l : Bool) (u u' v w : Vec) :
    polar k l (plus u u') v w = polar k l u v w + polar k l u' v w := by
  simp only [polar,raw_add1,raw_add2,raw_add3]
  omega

theorem scale_left_nat (k : Int) (m : Nat) (l : Bool) (u v w : Vec) :
    polar k l (scale (m : Int) u) v w = (m : Int)*polar k l u v w := by
  induction m with
  | zero =>
    cases l <;> simp [polar,raw,scale,cell]
  | succ m ih =>
    have step : scale ((m+1 : Nat) : Int) u = plus (scale (m : Int) u) u := by
      simp [scale,plus,Int.add_mul]
    rw [step,add_left,ih]
    simp [Int.add_mul]

theorem scale_left (k m : Int) (hm : 0 ≤ m) (l : Bool) (u v w : Vec) :
    polar k l (scale m u) v w = m*polar k l u v w := by
  simpa only [Int.toNat_of_nonneg hm] using scale_left_nat k m.toNat l u v w

inductive Cone (rays : List Vec) : Vec → Prop where
  | ray {v} : v ∈ rays → Cone rays v
  | add {v w} : Cone rays v → Cone rays w → Cone rays (plus v w)
  | mul {v} (k : Int) : 0 ≤ k → Cone rays v → Cone rays (scale k v)

private theorem extendSlot {rays : List Vec} (k : Int) (l : Bool) (v w : Vec)
    (positive : ∀ u, u ∈ rays → 0 ≤ polar k l u v w) {u : Vec} (h : Cone rays u) :
    0 ≤ polar k l u v w := by
  induction h with
  | ray h => exact positive _ h
  | add _ _ ih jh => rw [add_left]; omega
  | mul m hm _ ih => rw [scale_left _ _ hm]; exact Int.mul_nonneg hm ih

/-- Nonnegative polar values on all ray triples certify the cubic on the entire cone. -/
theorem certified {rays : List Vec} (k : Int) (l : Bool)
    (good : ∀ u, u ∈ rays → ∀ v, v ∈ rays → ∀ w, w ∈ rays → 0 ≤ polar k l u v w)
    {p : Vec} (hp : Cone rays p) : 0 ≤ raw k l p p p := by
  have grow (u : Vec) (hu : u ∈ rays) (v : Vec) (hv : v ∈ rays) : 0 ≤ polar k l p u v :=
    extendSlot k l u v (fun w hw => good w hw u hu v hv) hp
  have grow2 (v : Vec) (hv : v ∈ rays) : 0 ≤ polar k l p p v :=
    extendSlot k l p v (fun u hu => (sym12 k l p u v).symm ▸ grow u hu v hv) hp
  have grow3 : 0 ≤ polar k l p p p := extendSlot k l p p (fun v hv => by
    rw [sym12 k l p v p, sym23 k l p p v]
    exact grow2 v hv) hp
  rw [diagonal] at grow3
  omega

#print axioms certified
end FleetHelpers.SquarePolar
