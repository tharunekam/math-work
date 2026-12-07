import Init

namespace Erdos132.RegularFourteenEqualityCounts

/-- Residue coefficients of a + b·s, with s²=11 over F₁₀₀₉. -/
abbrev Elem := Nat × Nat

def add (x y : Elem) : Elem := ((x.1+y.1)%1009,(x.2+y.2)%1009)
def neg (x : Elem) : Elem := ((1009-x.1)%1009,(1009-x.2)%1009)
def mul (x y : Elem) : Elem :=
  ((x.1*y.1+11*x.2*y.2)%1009,(x.1*y.2+x.2*y.1)%1009)
def natE (x : Nat) : Elem := (x%1009,0)
def shift (x y : Elem) : Elem := add x (neg y)
def zero : Elem := (0,0)
def one : Elem := (1,0)

def cs : List Nat := [2,335,224,39,733,329,510,0,499,680,276,970,785,674,1007,674,785,970,276,680,499,0,510,329,733,39,224,335,2]
def old : List Nat := [787,278,501,512,735,226,4]
def chord (i j : Nat) : Elem := natE (1009+2-cs[2*((i-j)+(j-i))]!)
def coeff (v : Nat) : List Nat := (List.range (8-v)).map (fun i => cs[2*i+v]!)

abbrev Triple := Nat × Nat × Nat

def tripleKey (i j k : Nat) := 2^i+2^j+2^k
def normalKey (a : Triple) := ((List.range 14).flatMap (fun t =>
  [tripleKey ((t+a.1)%14) ((t+a.2.1)%14) ((t+a.2.2)%14),
   tripleKey ((t+14-a.1)%14) ((t+14-a.2.1)%14) ((t+14-a.2.2)%14)])).foldl min 16384

def triples : List Triple := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,2,4),(0,2,5),(0,2,6),(0,2,7),(0,2,8),(0,3,6),(0,3,7),(0,3,8),(0,4,8),(0,4,9)]
def keys : List Nat := [7,11,19,35,67,131,21,37,69,133,261,73,137,265,273,529]
def seeds : Array Elem := #[(500,0),(330,0),(277,0),(971,0),(786,0),(336,0),(1008,0),(0,0),(1,0),(911,0),(112,760),(112,942),(112,901),(1008,0),(112,434),(0,0),(129,0),(732,0),(871,983),(245,0),(734,0),(825,0),(871,857),(733,0),(590,0),(151,0),(509,0),(511,0),(679,0),(18,0),(6,0),(510,0),(80,0),(650,0),(1008,0),(1,0),(169,0),(517,0),(505,0),(0,0),(405,0),(1008,0),(138,983),(521,0),(1,0),(92,0),(138,857),(0,0),(786,0),(687,0),(897,760),(897,942),(897,901),(784,0),(897,434),(785,0),(498,0),(328,0),(275,0),(969,0),(784,0),(334,0),(1006,0),(1007,0),(10,0),(672,449),(672,448),(537,0),(624,0),(672,336),(672,446),(0,0),(524,478),(346,0),(906,0),(919,0),(326,0),(814,0),(524,346),(0,0),(669,772),(669,876),(669,839),(669,809),(125,0),(158,0),(576,0),(0,0),(0,336),(0,503),(422,0),(0,273),(0,327),(994,0),(860,0),(0,0),(340,772),(340,876),(340,839),(340,809),(805,0),(838,0),(247,0),(680,0),(485,478),(307,0),(867,0),(880,0),(287,0),(775,0),(485,346),(970,0),(684,0),(337,449),(337,448),(202,0),(289,0),(337,336),(337,446),(674,0)]
def signs (b : Nat) := [natE b,neg (natE b)]

def table (v k h : Nat) : Elem × Elem :=
  let x := seeds[(8*v+k)*8+h]!
  let q := natE ((coeff v)[k]!)
  (x,shift q x)

def count (v : Nat) (b : Elem) (s : Triple) : Nat :=
  let b2 := mul b b
  let rows := (coeff v).map (fun q => shift (add one b2) (mul b (natE q)))
  let secondary := [chord s.1 s.2.1,chord s.1 s.2.2,chord s.2.1 s.2.2]
  ((old.map natE) ++ [one,b2] ++ rows ++ secondary.map (mul b2)).eraseDups.length

def survivors (v : Nat) (b : Elem) (a : Triple) : Bool := (v==0) &&
  (((signs 500).contains b && normalKey a==529) ||
   ((signs 734).contains b && normalKey a==7) ||
   ((signs 223).contains b && normalKey a==73))

def validRoot (v : Nat) (b : Elem) : Bool :=
  b==zero || b==one || b==neg one || triples.all (fun s => decide (14<count v b s) || survivors v b s)

def row (v k : Nat) := (List.range 8).all (fun h =>
  let (a,b) := table v k h
  add a b==natE ((coeff v)[k]!) &&
  mul a b==shift one (natE ((old++[1])[h]!)) && validRoot v a && validRoot v b)

def allTriples := (List.range 14).all (fun i => (List.range 14).all (fun j =>
  (List.range 14).all (fun k => decide (¬(i<j ∧ j<k)) || keys.contains (normalKey (i,j,k)))))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem listed_keys : triples.map normalKey=keys := by decide +kernel
theorem triple_orbits : allTriples=true := by decide +kernel

theorem row_0_0 : row 0 0=true := by decide +kernel
theorem row_0_1 : row 0 1=true := by decide +kernel
theorem row_0_2 : row 0 2=true := by decide +kernel
theorem row_0_3 : row 0 3=true := by decide +kernel
theorem row_0_4 : row 0 4=true := by decide +kernel
theorem row_0_5 : row 0 5=true := by decide +kernel
theorem row_0_6 : row 0 6=true := by decide +kernel
theorem row_0_7 : row 0 7=true := by decide +kernel
theorem row_1_0 : row 1 0=true := by decide +kernel
theorem row_1_1 : row 1 1=true := by decide +kernel
theorem row_1_2 : row 1 2=true := by decide +kernel
theorem row_1_3 : row 1 3=true := by decide +kernel
theorem row_1_4 : row 1 4=true := by decide +kernel
theorem row_1_5 : row 1 5=true := by decide +kernel
theorem row_1_6 : row 1 6=true := by decide +kernel

#print axioms listed_keys
#print axioms triple_orbits
#print axioms row_0_0
#print axioms row_0_1
#print axioms row_0_2
#print axioms row_0_3
#print axioms row_0_4
#print axioms row_0_5
#print axioms row_0_6
#print axioms row_0_7
#print axioms row_1_0
#print axioms row_1_1
#print axioms row_1_2
#print axioms row_1_3
#print axioms row_1_4
#print axioms row_1_5
#print axioms row_1_6

end Erdos132.RegularFourteenEqualityCounts
