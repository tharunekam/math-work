import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean

abbrev Decls := Std.HashMap Name ConstantInfo

/-- Use the most private genuine artifact, including proof bodies, as in LeanChecker. -/
unsafe def readDecls (file : System.FilePath) : IO (ModuleData × Decls) := do
  let mut files := #[file]
  let server := OLeanLevel.server.adjustFileName file
  if ← server.pathExists then
    files := files.push server
    let priv := OLeanLevel.private.adjustFileName file
    if ← priv.pathExists then files := files.push priv
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw <| IO.userError "empty original module"
  let some (first, _) := parts[0]? | throw <| IO.userError "missing exported module part"
  let mut decls : Decls := {}
  for n in data.constNames, ci in data.constants do
    unless n == ci.name do throw <| IO.userError s!"misnamed constant: {n}"
    decls := decls.insert n ci
  return (first, decls)


/-- Hints select files only. All ConstantInfos are read from the actual pinned artifacts. -/
structure DataCache where
  hints : Std.HashMap String String := {}
  mods : Std.HashSet String := {}
  loaded : Std.HashSet String := {}
  pool : Decls := {}
  owners : Std.HashMap Name String := {}
  ownerFiles : Std.HashMap String String := {}
  selected : Decls := {}
  seen : NameSet := {}
  external : Nat := 0

def ownerHints (s : DataCache) (n : Name) : List String := Id.run do
  let original := n.toString
  let mut prefixName := n
  let mut choices : List String := []
  while prefixName != .anonymous do
    if let some hint := s.hints[prefixName.toString]? then choices := choices ++ [hint]
    prefixName := prefixName.getPrefix
  if original.startsWith "_private." then
    let mut path := ""
    for field in (original.splitOn ".").drop 1 do
      path := if path.isEmpty then field else path ++ "." ++ field
      if s.mods.contains path then choices := path :: choices
  return choices.eraseDups

unsafe def selectActual (env : Environment) (starting : List Name) (initial : DataCache) : IO DataCache := do
  let mut s := initial
  let mut todo := starting
  while !todo.isEmpty do
    let some n := todo.head? | break
    todo := todo.drop 1
    if s.seen.contains n then continue
    s := {s with seen := s.seen.insert n}
    if (env.toKernelEnv.find? n).isSome then continue
    if !s.pool.contains n then
      let mut choices := ownerHints s n
      unless s.hints.contains n.toString do
        let result ← IO.Process.output {cmd := "python", args := #["-B", "/tmp/3727-runtime/lookup.py", n.toString]}
        let owner := result.stdout.trimAscii.toString
        unless owner.isEmpty do choices := owner :: choices
      for owner in choices.eraseDups do
        if !s.loaded.contains owner then
          let status ← IO.FS.readFile "/proc/self/status"
          let mem := ((status.splitOn "\n").find? (·.startsWith "VmRSS:")).getD ""
          let kb := (((mem.splitOn ":").getD 1 "").trimAscii.toString.splitOn " ").head?.bind String.toNat?
          if kb.any (· > 780000) then throw <| IO.userError s!"resident memory budget {mem}, owners {s.loaded.size}, selected {s.selected.size}"
          if s.loaded.size % 50 == 0 then IO.println s!"owner {s.loaded.size}, closure {s.selected.size}, {mem}"
          if s.loaded.size ≥ 430 then throw <| IO.userError s!"owner limit 430 before {n}, selected {s.selected.size}"
          let ownerFile ← findOLean owner.toName
          let (_, contents) ← readDecls ownerFile
          let mut pool := s.pool
          let mut owners := s.owners
          for (x,ci) in contents.toList do
            unless pool.contains x do
              pool := pool.insert x ci
              owners := owners.insert x owner
          s := {s with pool, owners, loaded := s.loaded.insert owner, ownerFiles := s.ownerFiles.insert owner ownerFile.toString}
        if s.pool.contains n then break
    let some ci := s.pool[n]? | throw <| IO.userError s!"missing authentic constant {n}, hints {ownerHints s n}, selected {s.selected.size}, files {s.loaded.size}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe/partial dependency {n}"
    if ci matches .axiomInfo _ then throw <| IO.userError s!"unapproved additional axiom {n}"
    if s.selected.size ≥ 14000 then throw <| IO.userError s!"declaration limit, near {n}"
    s := {s with selected := s.selected.insert n ci}
    todo := ci.getUsedConstantsAsSet.toList ++ todo
    match ci with
    | .inductInfo v =>
      todo := v.all ++ v.ctors ++ (v.all.map (· ++ `rec)) ++ todo
    | .ctorInfo v => todo := v.induct :: todo
    | .recInfo v => todo := v.all ++ todo
    | _ => pure ()
  return s

unsafe def main (args : List String) : IO Unit := do
  let ownership :: modules :: files :: targets := args | throw <| IO.userError "arguments expected"
  initSearchPath (← findSysroot)
  let mut s : DataCache := {}
  for line in (← IO.FS.readFile ownership).splitOn "\n" do
    if let [moduleName, n] := line.splitOn "\t" then
      s := {s with hints := s.hints.insert n moduleName}
  for line in (← IO.FS.readFile modules).splitOn "\n" do
    s := {s with mods := s.mods.insert line}
  for file in files.splitOn "," do
    let (_, contents) ← readDecls file
    let mut pool := s.pool
    for (n,ci) in contents.toList do
      if let some other := pool[n]? then
        unless other.type == ci.type && other.levelParams == ci.levelParams do
          throw <| IO.userError s!"incompatible primary sources overlap at {n}"
      else pool := pool.insert n ci
    s := {s with pool}
  let primary := s.pool
  let imports : Array Import := #[{module := `Init}]
  let (_, raw) ← importModulesCore imports |>.run
  let env ← finalizeImport raw imports {} 0 false false (isModule := true)
  IO.println s!"baseline Init imports {env.header.moduleNames.size}, hints {s.hints.size}, primary object declarations {s.pool.size}"
  for target in targets do
    s ← selectActual env [target.toName] s
    IO.println s!"closure after {target}: selected={s.selected.size} actual owner files={s.loaded.size}"
  let names := targets.map String.toName
  let originalNames := [`Erdos1052.properUnitaryDivisors, `Erdos1052.IsUnitaryPerfect, `OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul]
  let anchored := names ++ originalNames.filter (fun n => primary.contains n && s.selected.contains n)
  if names.contains `UnitaryPrimeHalfDescent.level24_components then
    unless originalNames.all s.selected.contains do throw <| IO.userError "application closure lacks an authentic original prerequisite"
  for n in anchored do
    let some actual := s.selected[n]? | throw <| IO.userError s!"unselected explicit target {n}"
    let some expected := primary[n]? | throw <| IO.userError s!"target absent from explicit primary objects {n}"
    let sameKind := match actual, expected with
      | .defnInfo _, .defnInfo _ | .thmInfo _, .thmInfo _ => true
      | _, _ => false
    unless sameKind && actual.name == expected.name && actual.levelParams == expected.levelParams && actual.type == expected.type && actual.value? (allowOpaque := true) == expected.value? (allowOpaque := true) do
      throw <| IO.userError s!"proof identity differs for explicit primary {n}"
  IO.println s!"canonical primary declaration kinds, names, universe levels, kernel types and stored proof bodies identical for {anchored.eraseDups.length} distinct names"
  let checked ← env.replay s.selected
  for target in targets do
    unless (checked.toKernelEnv.find? target.toName).isSome do throw <| IO.userError s!"missing replay result {target}"
    let axioms ← (collectAxioms (m := CoreM) target.toName).toIO' {fileName := "selective", fileMap := default} {env := checked}
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do throw <| IO.userError s!"unexpected axioms {target} {axioms}"
    IO.println s!"genuine kernel replay {target}: {axioms}"
  if let some stem ← IO.getEnv "SELECTIVE_LEDGER" then
    let entries := s.selected.toList.filterMap fun (n, _) => s.owners[n]?.map fun owner => owner ++ "\t" ++ n.toString
    IO.FS.writeFile (stem ++ "-names.tsv") (String.intercalate "\n" entries ++ "\n")
    IO.FS.writeFile (stem ++ "-files.tsv") (String.intercalate "\n" (s.ownerFiles.toList.map fun (owner, file) => owner ++ "\t" ++ file) ++ "\n")
  IO.println "all selected original proof bodies and definitions replayed in pinned kernel"
