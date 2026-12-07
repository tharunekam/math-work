module
import Lean
import all Expdb.Basic.Definitions
import all Expdb.Basic.Asymptotics
import all Expdb.Basic.PowerAsymptotics
import all Expdb.Basic.AutomaticUniformity
import all Expdb.Mathlib.IteratedDeriv
import all Expdb.ExponentialSums.PhaseFunctions
import all Expdb.ExponentialSums.LogPhase
import all Expdb.ExponentialSums.FixedExponentialSum
import all Expdb.ExponentialSums.ExponentSumGrowth
import all Expdb.ExponentialSums.ExponentSumGrowthNonAsymptotic
import all Expdb.Mathlib.EulerMaclaurin
import all Expdb.ExponentialSums.OscillatoryBounds
import all Expdb.Fourier.Bump
import all Expdb.Fourier.L2Integral
import all Expdb.ExponentialSums.TrivialBounds
import all Expdb.ExponentialSums.ScaleTransfer
import all Expdb.ExponentialSums.UpperSemicontinuity
import all Expdb.ExponentialSums.DifferencePhase
import all Expdb.Mathlib.VanDerCorput
import all Expdb.ExponentialSums.Differencing
import all Expdb.ExponentialSums.AProcess
import all Expdb.Basic.DerivativeAsymptotics
import all Expdb.Mathlib.SmoothExtension
import all Expdb.ExponentialSums.PhaseExtension
import all Expdb.Mathlib.InverseFunction
import all Expdb.Mathlib.QuadraticNormalization
import all Expdb.Mathlib.StationaryPhase
import all Expdb.ExponentialSums.DualPhase
import all Expdb.Mathlib.FourierCompletion
import all Expdb.ExponentialSums.SmoothCompletion
import all Expdb.Mathlib.Poisson
import all Expdb.Mathlib.NonstationaryPhase
import all Expdb.ExponentialSums.ExponentialSumTransformation
import all Expdb.Mathlib.PartialSummation
import all Expdb.ExponentialSums.BProcess
import all Expdb.ExponentialSums.ExponentSumGrowthBounds
import all Expdb.ExponentialSums.ExponentPairs
import all Expdb.ExponentialSums.ExponentPairsNonAsymptotic
import all PairFacts
import all ExponentPairs
import all CanonicalPhases
import all Normalized
import all AllScales
import all CriticalLine
import all DensityTail
import all IntegerWindow
import all ClassicalGap

open Lean

/-- Inspect the compiled proof terms and their original source positions. This command is
a publication-planning tool and is never imported by a submitted proof. -/
set_option maxHeartbeats 0 in
run_cmd do
  let environment ← getEnv
  let included : Array String := #["Expdb.Basic.Definitions", "Expdb.Basic.Asymptotics", "Expdb.Basic.PowerAsymptotics", "Expdb.Basic.AutomaticUniformity", "Expdb.Mathlib.IteratedDeriv", "Expdb.ExponentialSums.PhaseFunctions", "Expdb.ExponentialSums.LogPhase", "Expdb.ExponentialSums.FixedExponentialSum", "Expdb.ExponentialSums.ExponentSumGrowth", "Expdb.ExponentialSums.ExponentSumGrowthNonAsymptotic", "Expdb.Mathlib.EulerMaclaurin", "Expdb.ExponentialSums.OscillatoryBounds", "Expdb.Fourier.Bump", "Expdb.Fourier.L2Integral", "Expdb.ExponentialSums.TrivialBounds", "Expdb.ExponentialSums.ScaleTransfer", "Expdb.ExponentialSums.UpperSemicontinuity", "Expdb.ExponentialSums.DifferencePhase", "Expdb.Mathlib.VanDerCorput", "Expdb.ExponentialSums.Differencing", "Expdb.ExponentialSums.AProcess", "Expdb.Basic.DerivativeAsymptotics", "Expdb.Mathlib.SmoothExtension", "Expdb.ExponentialSums.PhaseExtension", "Expdb.Mathlib.InverseFunction", "Expdb.Mathlib.QuadraticNormalization", "Expdb.Mathlib.StationaryPhase", "Expdb.ExponentialSums.DualPhase", "Expdb.Mathlib.FourierCompletion", "Expdb.ExponentialSums.SmoothCompletion", "Expdb.Mathlib.Poisson", "Expdb.Mathlib.NonstationaryPhase", "Expdb.ExponentialSums.ExponentialSumTransformation", "Expdb.Mathlib.PartialSummation", "Expdb.ExponentialSums.BProcess", "Expdb.ExponentialSums.ExponentSumGrowthBounds", "Expdb.ExponentialSums.ExponentPairs", "Expdb.ExponentialSums.ExponentPairsNonAsymptotic", "PairFacts", "ExponentPairs", "CanonicalPhases", "Normalized", "AllScales", "CriticalLine", "DensityTail", "IntegerWindow", "ClassicalGap"]
  let mut pending : Array Name := #[`Fleet687.ClassicalGap.registered_gap, `Fleet687.ClassicalGap.registered_mass]
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some modIdx := environment.getModuleIdxFor? name | continue
    let some modName := environment.header.moduleNames[modIdx.toNat]? | continue
    if !included.contains modName.toString then continue
    let some info := environment.checked.get.find? name | throwError "missing checked constant {name}"
    let dependencies := info.getUsedConstantsAsSet.toArray
    let localDeps := dependencies.filter fun dep =>
      match environment.getModuleIdxFor? dep with
      | none => false
      | some idx => (environment.header.moduleNames[idx.toNat]?.map Name.toString).any included.contains
    let position ← findDeclarationRanges? name
    let span := position.map fun p =>
      #[p.range.pos.line, p.range.pos.column, p.range.endPos.line, p.range.endPos.column]
    let kind := match info with
      | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson modName.toString), ("kind", toJson kind),
      ("hasValue", toJson (info.value? (allowOpaque := true)).isSome),
      ("span", toJson span), ("dependencies", toJson (localDeps.map Name.toString))]
    liftIO <| IO.println ("W843-CLOSURE " ++ row.compress)
    pending := pending ++ localDeps
