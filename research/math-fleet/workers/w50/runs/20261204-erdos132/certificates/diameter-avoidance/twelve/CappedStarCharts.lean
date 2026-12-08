import CappedStarElimination

namespace Erdos132.CappedStar
open Erdos132.FourCoefficient

inductive Kind where | hex | hept
deriving DecidableEq, Repr

def modulus : Kind→Modulus
  | .hex=>.linear 0
  | .hept=>.cubic (-1) 6 (-5)

def parameter : K (modulus .hept) := ⟨⟨0,1,0,0⟩,rfl⟩
def old : (c : Kind)→Nat→K (modulus c)
  | .hex,0=>integer _ 1
  | .hex,1=>integer _ 4
  | .hex,_=>integer _ 3
  | .hept,0=>integer _ 1
  | .hept,1=>parameter
  | .hept,_=>⟨⟨1,-2,1,0⟩,rfl⟩

def model : Kind→Nat
  | .hex=>0x2201490002440000
  | .hept=>0x101021148a04a440

def permute : Kind→Nat→Nat
  | .hex,2=>3
  | .hex,3=>2
  | _,i=>i

def base (c : Kind) (i j : Nat) : K (modulus c) :=
  let a:=min (permute c i) (permute c j)
  let b:=max (permute c i) (permute c j)
  if a=b then integer _ 0
  else old c ((model c / 8^(a*(13-a)/2+(b-a-1)))%8)

def radix : Kind→Nat | .hex=>4 | .hept=>5
def offset : Kind→Nat | .hex=>1 | .hept=>0
def digit (c : Kind) (code i : Nat) : Nat := (code/radix c^i)%radix c+offset c

def value (c : Kind) (w i : Nat) : Lin (modulus c) :=
  match digit c w i with
  | 3=>lx _
  | 4=>ly _
  | k=>lc (old c k)

structure Frame (m : Modulus) where
  a : K m
  c : K m
  t : K m
  g : K m
  u : Lin m
  v : Lin m

def frame (c : Kind) (w : Nat) : Frame (modulus c) :=
  let a:=base c 0 1
  let b:=base c 0 2
  let t:=minus (plus a b) (base c 1 2)
  ⟨a,b,t,minus (scaled 4 (times a b)) (times t t),
    linearAdd (lc a) (subtract (value c w 0) (value c w 1)),
    linearAdd (lc b) (subtract (value c w 0) (value c w 2))⟩

def constraint (c : Kind) (w i : Nat) : Lin (modulus c) :=
  let f:=frame c w
  let d:=base c 0 i
  let W:=minus (plus f.a d) (base c 1 i)
  let Z:=minus (plus f.c d) (base c 2 i)
  let coefficientU:=minus (scaled 2 (times f.c W)) (times f.t Z)
  let coefficientV:=minus (scaled 2 (times f.a Z)) (times f.t W)
  linearAdd (scalar f.g (subtract (subtract (value c w i) (value c w 0)) (lc d)))
    (linearAdd (scalar coefficientU f.u) (scalar coefficientV f.v))

def normConstraint (c : Kind) (w : Nat) : Quad (modulus c) :=
  let f:=frame c w
  subtract (linearAdd (subtract (scalar f.c (prod f.u f.u)) (scalar f.t (prod f.u f.v)))
    (scalar f.a (prod f.v f.v))) (scalar f.g (prod (value c w 0) (lc (integer _ 1))))

def constraints (c : Kind) (w : Nat) : List (Quad (modulus c)) :=
  ([3,4,5,6].flatMap fun i=>
    let r:=constraint c w i
    [prod r (lc (integer _ 1)),prod r (lx _),prod r (ly _)])++[normConstraint c w]

/-- A physical five-colour chart makes all four targets nonzero. -/
def targets (c : Kind) : List (Quad (modulus c)) :=
  let one:=lc (integer (modulus c) 1)
  [prod one one,prod (lx _) one,prod (ly _) one,
   prod (subtract (lx _) (lc (old c 0))) (subtract (ly _) (lc (old c 0)))]

def hues (c : Kind) (w : Nat) := ((List.range 7).map (digit c w)).eraseDups
def eligible (c : Kind) (w : Nat) : Bool :=
  (hues c w).contains 4 && (c==.hex || decide (4≤(hues c w).length))

def checked (c : Kind) (w : Nat) : Bool := !eligible c w || refutes (constraints c w) (targets c)

@[simp] theorem lplus {m} (t x y : ℝ) (a b : Lin m) :
    lval t x y (linearAdd a b)=lval t x y a+lval t x y b := by
  simp [linearAdd,lval]; ring
@[simp] theorem lminus {m} (t x y : ℝ) (a b : Lin m) :
    lval t x y (subtract a b)=lval t x y a-lval t x y b := by
  simp [subtract,lval]; ring
theorem lscale {m t} (hr : equation m t=0) (x y : ℝ) (a : K m) (b : Lin m) :
    lval t x y (scalar a b)=ev t a*lval t x y b := by
  simp [scalar,lval,ev_times hr]; ring
@[simp] theorem lconst {m} (t x y : ℝ) (a : K m) : lval t x y (lc a)=ev t a := by simp [lval,lc]
@[simp] theorem lxval {m} (t x y : ℝ) : lval t x y (lx m)=x := by simp [lval,lx]
@[simp] theorem lyval {m} (t x y : ℝ) : lval t x y (ly m)=y := by simp [lval,ly]

theorem reject (c : Kind) (w : Nat) (t X Y : ℝ) (hr : equation (modulus c) t=0)
    (irr : Irreducible (modulusPoly (modulus c)))
    (active : eligible c w=true) (verified : checked c w=true)
    (nonX : X≠0) (nonY : Y≠0)
    (apartX : X≠ev t (old c 0)) (apartY : Y≠ev t (old c 0))
    (linear : ∀ i∈[3,4,5,6],lval t X Y (constraint c w i)=0)
    (quadratic : qval t X Y (normConstraint c w)=0) : False := by
  have proof : refutes (constraints c w) (targets c)=true := by
    simpa only [checked,active,Bool.not_true,Bool.false_or] using verified
  apply refutes_sound hr irr X Y proof
  · intro r h
    rcases List.mem_append.mp h with a|b
    · obtain ⟨i,hi,atI⟩ := List.mem_flatMap.mp a
      simp only [List.mem_cons,List.not_mem_nil,or_false] at atI
      rcases atI with rfl|rfl|rfl <;> simp [prod_value hr,linear i hi]
    · obtain rfl := List.mem_singleton.mp b
      exact quadratic
  · intro v h
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;>
      simp [prod_value hr,nonX,nonY,sub_ne_zero.mpr apartX,sub_ne_zero.mpr apartY]

end Erdos132.CappedStar
#print axioms Erdos132.CappedStar.reject
