import LeanChecker

/- Replay just this module. LeanChecker.replayFromImports is the routine used
by the distribution's leanchecker to replay a named module against its imports. -/
#eval show IO Unit from do
  let some sysroot := (← IO.appPath).parent.bind System.FilePath.parent
    | throw <| IO.userError "cannot locate the Lean sysroot"
  Lean.initSearchPath sysroot
  replayFromImports `SplitTree
  IO.println "Replayed the declarations of SplitTree against their imports."
