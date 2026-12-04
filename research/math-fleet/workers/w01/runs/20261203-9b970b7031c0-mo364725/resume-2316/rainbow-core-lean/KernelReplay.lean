import LeanChecker

/- Replay just this module. LeanChecker.replayFromImports is the routine used
by the distribution's leanchecker to replay a named module against its imports. -/
#eval show IO Unit from do
  let some sysroot := (← IO.appPath).parent.bind System.FilePath.parent
    | throw <| IO.userError "cannot locate the Lean sysroot"
  Lean.initSearchPath sysroot
  replayFromImports `Arithmetic
  replayFromImports `RainbowCore
  IO.println "Replayed the declarations of Arithmetic and RainbowCore against their imports."
