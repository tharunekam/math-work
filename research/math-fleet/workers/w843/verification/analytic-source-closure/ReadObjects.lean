import Lean.Environment
import Lean.DeclarationRange
import Lean.Util.FoldConsts
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Printer

open Lean

/- This standalone publication-planning reader inspects the original compiled
module data. It is separate from every mathematical submission. -/
unsafe def main (args : List String) : IO UInt32 := do
  for arg in args do
    let file : System.FilePath := arg
    let mut files := #[file]
    for suffix in [".server", ".private"] do
      let next : System.FilePath := arg ++ suffix
      if ← next.pathExists then files := files.push next
    let parts ← readModuleDataParts files
    let mut constants : Std.HashMap Name ConstantInfo := {}
    let mut ranges : Std.HashMap Name DeclarationRanges := {}
    for (data, _) in parts do
      for info in data.constants do
        constants := constants.insert info.name info
      for (extension, entries) in data.entries do
        if extension == declRangeExt.name then
          for entry in entries do
            let (name, span) : Name × DeclarationRanges := unsafeCast entry
            ranges := ranges.insert name span
    IO.println ("W843-MODULE " ++ (Json.mkObj [
      ("file", toJson arg), ("parts", toJson parts.size),
      ("constants", toJson constants.size), ("ranges", toJson ranges.size)]).compress)
    for (name, info) in constants.toArray do
      let span := (ranges[name]?).map fun p =>
        #[p.range.pos.line, p.range.pos.column, p.range.endPos.line, p.range.endPos.column]
      let kind := match info with
        | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
      IO.println ("W843-OBJECT " ++ (Json.mkObj [
        ("name", toJson name.toString), ("file", toJson arg),
        ("kind", toJson kind), ("span", toJson span),
        ("hasValue", toJson (info.value? (allowOpaque := true)).isSome),
        ("dependencies", toJson (info.getUsedConstantsAsSet.toArray.map Name.toString))]).compress)
  return 0
