module
public import Mathlib.NumberTheory.LucasPrimality
public import MathFleet.W406.LucasArithmetic.Core
public section
#eval do
  let out ← IO.getStdout
  out.putStrLn "LucasPrimality and exact scalar Core imports loaded"
  out.flush
#check lucas_primality
