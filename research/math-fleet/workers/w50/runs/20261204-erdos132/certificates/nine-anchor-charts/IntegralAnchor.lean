import Init

namespace Erdos132.IntegralAnchor

abbrev Coeff := Int × Int
abbrev Point := Coeff × Coeff
abbrev Pins := Nat × Nat × Nat

structure Chart where
  pins : Pins
  center : Point
  left : List Point
  right : List Point

structure Profile where
  point : Point
  counts : List Nat
  singles : List (Nat × Nat)

structure Datum where
  trace : Int
  constant : Int
  metricXX : Coeff
  metricXY : Coeff
  metricYY : Coeff
  distanceScale : Int
  word : Nat
  lengths : List Coeff
  sites : List Point
  centers : List (Pins × Point)
  charts : List Chart
  profiles : List Profile
  missing : List Coeff

def plus (x y : Coeff) : Coeff := (x.1+y.1,x.2+y.2)
def minus (x y : Coeff) : Coeff := (x.1-y.1,x.2-y.2)
def scale (a : Int) (x : Coeff) : Coeff := (a*x.1,a*x.2)
def multiply (d : Datum) (x y : Coeff) : Coeff :=
  (x.1*y.1+d.constant*x.2*y.2,x.1*y.2+x.2*y.1+d.trace*x.2*y.2)

def pointPlus (x y : Point) : Point := (plus x.1 y.1,plus x.2 y.2)
def pointMinus (x y : Point) : Point := (minus x.1 y.1,minus x.2 y.2)

def distance (d : Datum) (a b : Point) : Coeff :=
  let (x,y) := pointMinus a b
  let xx := multiply d d.metricXX (multiply d x x)
  let xy := multiply d d.metricXY (multiply d x y)
  let yy := multiply d d.metricYY (multiply d y y)
  scale d.distanceScale (plus (plus xx (scale 2 xy)) yy)

def generated (q : Chart) (i j h : Nat) : Point :=
  pointPlus (pointPlus q.center (pointMinus (q.left.getD i default) (q.left.getD j default)))
    (pointMinus (q.right.getD i default) (q.right.getD h default))

/-- Stops once too many distinct lengths outside the base spectrum are seen. -/
def rejects (d : Datum) (p : Point) (budget : Nat) (seen : List Coeff) : List Point → Bool
  | [] => false
  | q::qs =>
    let z := distance d p q
    if d.lengths.contains z || seen.contains z then rejects d p budget seen qs
    else if budget=0 then true
    else rejects d p (budget-1) (z::seen) qs

def Datum.coversPoint (d : Datum) (p : Point) : Bool :=
  d.sites.contains p || rejects d p (7-d.lengths.length) [] d.sites ||
    d.profiles.any fun r => r.point == p

def Datum.enumeration (d : Datum) : Bool :=
  let labels := List.range d.lengths.length
  (d.centers.all fun c => d.coversPoint c.2) &&
  (d.charts.all fun c => labels.all fun i => labels.all fun j => labels.all fun h =>
    d.coversPoint (generated c i j h))

def Profile.correct (d : Datum) (r : Profile) : Bool :=
  let row := d.sites.map (distance d r.point)
  let singles := (List.range row.length).filter fun j =>
    let z := row.getD j default
    !(d.lengths.contains z) && row.count z == 1
  (r.counts == d.lengths.map (fun z => row.count z)) &&
  (singles.all fun j => r.singles.any fun t =>
    t.2 == j && d.missing[t.1]? == row[j]?) &&
  (r.singles.all fun t => singles.contains t.2 && d.missing[t.1]? == row[t.2]?)

def Datum.histograms (d : Datum) : Bool :=
  (d.profiles.all fun r => r.correct d) && d.lengths.Nodup && d.missing.Nodup &&
    (d.profiles.map Profile.point).Nodup

theorem covers_center {d : Datum} (good : d.enumeration=true) (c) (mem : c∈d.centers) :
    d.coversPoint c.2=true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 c mem

theorem covers_generated {d : Datum} (good : d.enumeration=true) (c) (mem : c∈d.charts)
    {i j h : Nat} (hi : i<d.lengths.length) (hj : j<d.lengths.length)
    (hh : h<d.lengths.length) : d.coversPoint (generated c i j h)=true := by
  have charts := (Bool.and_eq_true_iff.mp good).2
  have atChart := List.all_eq_true.mp charts c mem
  have atI := List.all_eq_true.mp atChart i (List.mem_range.mpr hi)
  have atJ := List.all_eq_true.mp atI j (List.mem_range.mpr hj)
  exact List.all_eq_true.mp atJ h (List.mem_range.mpr hh)

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.covers_center
#print axioms Erdos132.IntegralAnchor.covers_generated
