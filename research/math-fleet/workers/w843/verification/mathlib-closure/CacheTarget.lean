import Cache.Hashing
open Lean Cache Cache.IO Cache.Hashing

/-- Run the pinned official hash function only on the new target. Previously installed hashes
    are taken from the original nine-root cache inventory. -/
def main (args : List String) : IO Unit := CacheM.run do
  let targets ← parseArgs ("lookup" :: args)
  let known ← IO.FS.readFile "../known-official-hashes.tsv"
  let mut seed : HashMemo := { rootHash := ← getRootHash }
  for line in known.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [m, h] =>
      let some n := h.toNat? | throw <| IO.userError "invalid imported hash"
      seed := { seed with cache := seed.cache.insert m.toName (some n.toUInt64) }
    | _ => throw <| IO.userError "invalid imported module"
  for (root, path) in targets.toList do
    let (value, memo) ← (getHash root path).run seed
    let some _ := value | throw <| IO.userError s!"no hash for {root}"
    for (m, h) in memo.hashMap.toList do
      IO.println s!"{root}\t{m}\t{h.asLTar}"
