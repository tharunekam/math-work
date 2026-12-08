import ConicPolynomialReduction
import ConicObserverPolynomials

namespace Erdos132.ConicForest
open Erdos132.RealRootCover (Coeffs agree)
open Erdos132.ConicReduction (Reduction Bezout valid validBezout)

structure Step where
  clean : Option Reduction
  join : Option Bezout
  out : Coeffs

def reduced : Option Reduction → Coeffs
  | none => []
  | some r => r.out

def checkClean (bad : List Coeffs) (raw : Coeffs) : Option Reduction → Bool
  | none => agree raw []
  | some r => agree raw r.raw && valid bad r

def checkJoin (p h out : Coeffs) : Option Bezout → Bool
  | none => agree out p || agree out h
  | some z => validBezout z && agree out z.out &&
      ((agree z.left p && agree z.right h) || (agree z.left h && agree z.right p))

def checkStep (bad : List Coeffs) (p raw : Coeffs) (s : Step) : Bool :=
  checkClean bad raw s.clean && checkJoin p (reduced s.clean) s.out s.join

def last (p : Coeffs) : List Step → Coeffs
  | [] => p
  | s::ss => last s.out ss

/-- A prefix of independent simultaneous constraints suffices to exclude a
branch or to propagate any of its necessary polynomial factors. -/
def steps (bad : List Coeffs) (p : Coeffs) : List Coeffs → List Step → Bool
  | _, [] => true
  | [], _::_ => false
  | f::fs, s::ss => checkStep bad p f s && steps bad s.out fs ss

end Erdos132.ConicForest
