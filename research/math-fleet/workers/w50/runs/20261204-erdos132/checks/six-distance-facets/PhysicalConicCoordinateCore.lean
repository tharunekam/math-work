import PhysicalConicParameterCore
import RealRootCoverCore

namespace Erdos132.ConicFrame
open Erdos132.ConicGram (Family Linear line originalSite originalHue gradX gradY)
open Erdos132.RealRootCover (Coeffs add sub scale agree)
open Erdos132.ReflectedPattern (digit)

structure Diagram where
  common : Coeffs
  hues : List Coeffs
  xs : List Coeffs
  ys : List Coeffs
  inverse : List Nat

def hue (C : Diagram) (i : Nat) : Coeffs := C.hues.getD i []
def invHue (C : Diagram) (i : Nat) : Nat := C.inverse.getD i 5
def xrow (C : Diagram) (i : Nat) : Coeffs := C.xs.getD i []
def yrow (C : Diagram) (i : Nat) : Coeffs := C.ys.getD i []

def denom (F : Family) : Coeffs := [F.quad.a,F.quad.b,F.quad.c]
def numU (F : Family) : Coeffs := sub (scale F.base.1 (denom F)) [gradX F,gradY F]
def numV (F : Family) : Coeffs := sub (scale F.base.2 (denom F)) [0,gradX F,gradY F]
def coeff (F : Family) (l : Linear) : Coeffs :=
  add (add (scale l.a (numU F)) (scale l.b (numV F))) (scale l.c (denom F))

def edge (F : Family) (C : Diagram) (i j : Nat) : Coeffs :=
  if i=j then [] else hue C (digit 7 F.sourceWord i j)

def horiz (F : Family) (C : Diagram) (h i : Nat) : Coeffs :=
  sub (add C.common (edge F C (originalSite F 0) i)) (edge F C (originalSite F h) i)

def ready (F : Family) (C : Diagram) : Prop :=
  0<F.scale ∧ originalHue F 0<5 ∧ agree C.common (scale F.scale (denom F))=true ∧
  (∀ h : Fin 3, originalSite F h<7) ∧
  (∀ h k : Fin 3,h≠k → originalSite F h≠originalSite F k ∧
    digit 7 F.sourceWord (originalSite F h) (originalSite F k)=originalHue F 0) ∧
  (∀ k : Fin 5, invHue C k<5 ∧ originalHue F (invHue C k)=k.val ∧
    agree (hue C k) (coeff F (line F (invHue C k)))=true) ∧
  (∀ i j : Fin 7,i≠j → digit 7 F.sourceWord i j<5) ∧
  ∀ i : Fin 7,
    agree (xrow C i) (sub (scale 2 (horiz F C 1 i)) (horiz F C 2 i))=true ∧
    agree (yrow C i) (sub (scale 2 (horiz F C 2 i)) (horiz F C 1 i))=true

instance (F : Family) (C : Diagram) : Decidable (ready F C) := by
  unfold ready
  infer_instance

end Erdos132.ConicFrame
