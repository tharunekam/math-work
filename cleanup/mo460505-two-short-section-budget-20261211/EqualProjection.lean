import Mathlib

namespace MO460505.EqualProjection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Base-three encoding of a projective vector or a two-by-three matrix. -/
def pc (p i : Nat) : Nat := p / (3 ^ (2-i)) % 3
def mc (m i : Nat) : Nat := m / (3 ^ (5-i)) % 3

def points : List Nat := (List.range 27).filter fun p =>
  if pc p 0 != 0 then pc p 0 == 1
  else if pc p 1 != 0 then pc p 1 == 1
  else pc p 2 == 1

def value (m p : Nat) : Nat × Nat :=
  ((mc m 0 * pc p 0 + mc m 1 * pc p 1 + mc m 2 * pc p 2) % 3,
   (mc m 3 * pc p 0 + mc m 4 * pc p 1 + mc m 5 * pc p 2) % 3)

def kernelPoints (u v : Nat) : List Nat :=
  points.filter fun p => value u p == value v p

def offAxes (u w p : Nat) : Bool :=
  (value u p).1 != (value w p).1 && (value u p).2 != (value w p).2

def edgeOK (u v : Nat) (others : List Nat) : Bool :=
  match kernelPoints u v with
  | [p] => others.all fun w => offAxes u w p
  | _ => false

def fixed : Nat := 246

def tripleOK (j : Nat) : Bool :=
  edgeOK 0 fixed [j] && edgeOK 0 j [fixed] && edgeOK fixed j [0]

def quadOK (i j : Nat) : Bool :=
  edgeOK 0 fixed [i,j] && edgeOK 0 i [fixed,j] &&
  edgeOK 0 j [fixed,i] && edgeOK fixed i [0,j] &&
  edgeOK fixed j [0,i] && edgeOK i j [0,fixed]

def candidates : List Nat :=
  (List.range 729).filter fun j => j != 0 && j != fixed && tripleOK j

def collinear (p q r : Nat) : Bool :=
  let a (i : Nat) : Int := (pc p i : Int)
  let b (i : Nat) : Int := (pc q i : Int)
  let c (i : Nat) : Int := (pc r i : Int)
  (a 0 * (b 1*c 2-b 2*c 1) - a 1*(b 0*c 2-b 2*c 0) +
    a 2*(b 0*c 1-b 1*c 0)) % 3 == 0

def tripleLineOK (j : Nat) : Bool :=
  match kernelPoints 0 fixed, kernelPoints 0 j, kernelPoints fixed j with
  | [p], [q], [r] => p != q && p != r && q != r && collinear p q r
  | _, _, _ => false

theorem candidates_exact : candidates =
    [43,53,71,79,118,131,146,157,202,209,230,235,287,295,313,323,
     365,370,391,398,443,454,469,482,520,521,547,548,595,599,623,
     625,677,679,703,707] := by decide

theorem triple_line_certificate : candidates.all tripleLineOK = true := by
  rw [candidates_exact]
  decide

theorem no_quadruple_certificate :
    candidates.all (fun i => candidates.all (fun j => i == j || !(quadOK i j))) = true := by
  rw [candidates_exact]
  decide

theorem pair_bound (n1 n2 n3 D : ℤ)
    (h1 : 0 ≤ n1) (h2 : 0 ≤ n2)
    (hm : n1+2*n2+3*n3 = 45) (hd : D = n2+3*n3) :
    D ≤ 45 ∧ 15 ≤ n1+n2+n3 := by omega

theorem moment_identity (S E U X R L D : ℤ)
    (hs : S = 369-3*E+6*U+2*X+R)
    (hp : 9*S-585 = 1980+6*L+24*D) :
    2*(L+4*D) = 252+18*U+6*X+3*(R-3*E) := by omega

end MO460505.EqualProjection

#print axioms MO460505.EqualProjection.candidates_exact
#print axioms MO460505.EqualProjection.triple_line_certificate
#print axioms MO460505.EqualProjection.no_quadruple_certificate
#print axioms MO460505.EqualProjection.pair_bound
#print axioms MO460505.EqualProjection.moment_identity
