import IntegralAnchor
import IntegralProjection
import NineSpectrumCore

namespace Erdos132.IntegralReference

open Erdos132.IntegralAnchor (Datum Coeff Point multiply minus)
open Erdos132.ReflectedSpectrum (System Equation)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.IntegralProjection (Model)

structure Pins where
  a : Nat
  b : Nat
  denominator : Int

def origin : Point := ((0,0),(0,0))

def Pins.correct (c : Pins) (d : Datum) : Bool :=
  decide (0<c.denominator ∧ c.a<9 ∧ c.b<9 ∧ d.distanceScale≠0) &&
  d.sites[0]? == some origin &&
  d.sites[c.a]? == some ((c.denominator,0),(0,0)) &&
  d.sites[c.b]? == some ((0,0),(c.denominator,0)) &&
  !(multiply d d.metricXX d.metricYY == multiply d d.metricXY d.metricXY)

def discriminants : List Int :=
  [-60,-15,8,12,24,48,96,108,112,132,180,192,297,432,768,1008]

/-- All three arithmetic certificates refer to the same physical labels,
the same old word and the same normalized field. -/
def consistent (s : System) (m : Model) (old : List Poly) (d : Datum) (c : Pins) : Bool :=
  c.correct d && s.palette==d.lengths.length && s.word==d.word &&
  m.lengths==d.lengths && m.trace==d.trace && m.constantTerm==d.constant &&
  old==s.equations.map Equation.target &&
  discriminants.contains (d.trace^2+4*d.constant)

end Erdos132.IntegralReference
