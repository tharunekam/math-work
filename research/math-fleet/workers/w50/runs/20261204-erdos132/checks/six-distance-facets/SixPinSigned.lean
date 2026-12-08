import ReflectedGramCore
import PackedSubword

namespace Erdos132.SixPinSigned

open Erdos132.ReflectedPattern (Certificate checked)
open Erdos132.PackedSubword (accepts)

structure Source where
  order : Nat
  cert : Certificate

def Source.valid (s : Source) : Bool := checked s.order 5 s.cert

structure Lift where
  order : Nat
  word : Nat
  source : Source
  sites : Nat
  hues : Nat

def Lift.valid (r : Lift) : Bool :=
  accepts r.order 5 r.source.order 5 r.word r.source.cert.word r.sites r.hues

end Erdos132.SixPinSigned
