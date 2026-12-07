import Init

namespace Erdos132.AbsoluteStar

structure Row where
  b : Int
  c : Int
  q0 : Int
  q1 : Int
  q2 : Int
deriving DecidableEq, Repr

def special : List (Int × Int) :=
  [(4,-8),(-8,4),(6,-8),(-8,6),(-4,8),(8,-4),(-6,8),(8,-6)]

def allowed (b q : Int) : Bool := b+q==0 || special.contains (b,q)

def options (a j k : Int) : List Int :=
  [-9,-8,-7,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,7,8,9].filter
    (fun q => allowed (j-a) q || allowed (k-a) q)

def census : List Row := (List.range 10).flatMap fun b =>
  (List.range 10).flatMap fun c =>
    if b=0 ∨ b≥c then [] else
      (options 0 b c).flatMap fun q0 =>
      (options b 0 c).flatMap fun q1 =>
      (options c 0 b).map fun q2 => ⟨b,c,q0,q1,q2⟩

/-- Each site is a sum of oriented sixtieth roots, with a negative sign absorbed by adding 30. -/
def sites (a : Row) : List (List Int) :=
  [[],[0],[a.b],[a.c],[0,a.q0+30],[a.b,a.b+a.q1+30],[a.c,a.c+a.q2+30]]

def displacement (p : List (List Int)) (i j : Nat) : List Int :=
  (p.getD i []) ++ ((p.getD j []).map (fun n => n+30))

/-- Endpoints bound 1000*cos(t*pi/30). Pick the nearest multiple of pi/6; each step
costs at most 105 by the cosine Lipschitz inequality and pi<3.15. -/
def interval (t : Int) : Int × Int :=
  let k := (t%60).toNat
  let m := min k (60-k)
  let j := (m+2)/5
  let gap : Int := Int.ofNat ((m:Int)-5*(j:Int)).natAbs
  let lo : List Int := [1000,866,500,0,-500,-867,-1000]
  let hi : List Int := [1000,867,500,0,-500,-866,-1000]
  (max (-1000) (lo.getD j 0-105*gap), min 1000 (hi.getD j 0+105*gap))

def sqBound (high : Bool) (k : Nat) (w : List Int) : Int :=
  (w.map fun a => (w.map fun b =>
    let d := interval ((k:Int)*(a-b))
    if high then d.2 else d.1).sum).sum

/-- The proper contacts are ordered as 0,1,b,c,Y₀,Y₁,Y₂. The middle contact exceeds
the marked length towards the old point on the same side as q₁. -/
def check (row : Row) (w : Nat) : Bool :=
  let k := w/64
  let i := (w/8)%8
  let j := w%8
  let p := sites row
  let forced := displacement p 5 (if row.q1>0 then 3 else 1)
  ([1,7,11,13,17,19,23,29] : List Nat).contains k &&
    decide (i<7 ∧ j<i) &&
    decide (sqBound true k forced < sqBound false k (displacement p i j))

def certificates : List Nat := [1909,884,1909,884,1900,1900,1909,1900,756,1908,1900,1900,885,1908,1900,1900,757,1250,757,1250,1250,1268,757,500,757,500,500,1516,757,1524,757,1900,1524,1900,500,500,483,501,501,1890,1900,1900,1900,498,1908,1268,501,501,1890,1900,1900,1900,501,491,1269,498,1513,884,501,491,1269,498,1513,1513,501,1900,1269,1900,1900,1900,884,884,884,884,884,1890,1900,1900,1900,1524,885,885,1890,1908,1890,1900,1900,1900,756,885,885,756,756,1525,756,756,1122,1140,885,885,1122,1140,884,1122,875,885,885,756,1516,1516,1516,756,1900,885,885,1268,1900,1900,1900,1268,1524,1524,757,1524,1524,1141,1140,1140,1524,1140,757,1140,1524,1900,1900,1524,1524,1890,757,1524,1268,1141,1266,1140,1890,1890,757,1140,1900,1900,1900,1900,1909,1909,1908,1908,1909,1909,1132,756,748,748,748,885,1525,757,492,500,492,885,500,757,1132,1132,1132,885,1525,757,1909,1909,1132,1132,1909,1909,1132,1140,498,498,748,501,501,1140,1132,1132,1132,498,498,1506,501,501,1516,1132,1132,1132,500,500,1140,501,501,1140,1132,1132,1132,1909,884,876,884,1909,884,876,884,498,748,756,756,739,756,756,748,756,498,1140,1506,498,1506,753,498,1506,753,498,748,885,498,738,756,1260,1260,756,498,1140,756,756,1132,756,756,1132,756,1524,1140,1132,1140,885,1140,1132,1140,1909,1525,1268,748,748,748,1524,500,1266,1524,500,1266,1909,500,1266,748,748,748,1140,1141,1900,1900,1141,1141,1900,1900,748,748,748,757,748,757,757,876,757,757,501,757,748,748,748,757,748,757,498,884,1269,1525,884,884,1900,884,1900,498,1908,1269,1525,884,1890,1900,1900,1900,1269,1268,1141,1268,748,748,748,1268,1269,1269,1141,1269,876,876,884,876,1269,1268,1141,1269,745,1268,745,1268,1269,1269,1141,756,748,748,748,756,1140,1140,1140,1524,1140,1524,1900,1900,1524,1890,1141,1141,738,756,738,748,748,748,1909,1909,1906,1906,1268,497,1909,1909,492,492,1908,500,1909,1909,492,492,482,500,885,1141,885,1140,501,884,1140,498,1269,885,1141,885,1516,1516,1516,1506,1506,1506,885,1141,885,492,492,492,500,482,482,1909,1909,1906,884,1260,1260,1909,884,884,884,1908,884,1909,1909,1516,1516,482,482,498,498,756,1525,748,756,1525,1137,756,1522,498,756,498,1140,757,1525,1140,1123,1525,1140,757,1522,1140,1506,482,482,482,492,492,492,1525,492,492,482,482,482,1140,1524,1516,1516,1140,1524,1909,1141,1140,1140,748,748,1909,1524,1516,1524,1507,1524,1909,1515,884,1260,1260,1260,1909,1515,1515,1909,489,489,1909,482,482,492,492,492,884,884,884,884,885,885,1900,1900,756,1268,885,1268,756,1260,1260,1268,757,747,884,757,1132,1132,1132,1132,757,1268,885,757,1260,1268,1260,1268,757,747,885,757,1260,1260,1260,1260,1524,757,1524,1524,1140,1525,1524,1132,1524,1521,757,1140,1525,1140,1525,1900,1900,1140,1909,1909,1906,1906,876,884,1909,1909,1908,884,876,884,1909,1909,1906,884,1524,884,756,756,739,756,756,756,739,756,756,1132,498,756,1141,1269,1522,757,1141,1266,1522,753,1140,1269,1140,757,756,1269,1506,756,756,482,482,756,482,482,482,482,757,1524,754,1524,1132,1140,757,757,756,1140,1132,1140,757,757,754,1524,1906,1140,1268,756,1138,756,1268,756,876,756,1909,1525,884,756,876,876,876,876,1909,1525,1140,1516,876,876,1140,876,1909,1525,1138,756,1909,873,1138,756,1140,1140,1140,1140,1141,1141,876,1524,1909,1524,1140,1140,1140,1140,1524,1524,1909,1909,748,748,1250,1140,748,748,1909,1909,1906,1140,1132,1132,1906,1524,1909,1524,1906,1524,1268,1524,1524,1524]

def checked : List Row → List Nat → Bool
  | [],[] => true
  | row::rows, w::ws => check row w && checked rows ws
  | _,_ => false

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem branch_count : census.length=714 := by decide +kernel

theorem checked_table : checked census certificates = true := by decide +kernel

theorem checked_sound {rows : List Row} {ws : List Nat} (ok : checked rows ws = true)
    (row : Row) (mem : row ∈ rows) : ∃ w, check row w=true := by
  induction rows generalizing ws with
  | nil => simp at mem
  | cons a tail ih =>
    cases ws with
    | nil => simp [checked] at ok
    | cons w rest =>
      simp only [checked, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with eq | later
      · subst row
        exact ⟨w,ok.1⟩
      · exact ih ok.2 later

theorem every_star_has_a_larger_conjugate_interval (row : Row) (mem : row ∈ census) :
    ∃ w, check row w=true := checked_sound checked_table row mem

#print axioms branch_count
#print axioms checked_table
#print axioms every_star_has_a_larger_conjugate_interval
end Erdos132.AbsoluteStar
