"use strict";
function addPacked(prepared, core, bound, shared, adapter) {
  const marker = "\nsection\nnamespace W844Interval4_3\n";
  const begin = prepared.indexOf(marker);
  if (begin < 0 || prepared.indexOf(marker, begin + 1) !== -1) throw Error("missing checkpoint section");
  const clean = source => source.split("\n").filter(l => !l.startsWith("import ") && !l.startsWith("#print axioms ")).join("\n").trim();
  const modules = [core.slice(0,core.indexOf("example : count 1")) + "end W844.PackedCount\n", bound, shared,
    adapter.replaceAll("W844MiddlePartitions4", "W844MiddleSlice4_3")];
  if (!core.includes("example : count 1")) throw Error("missing boundary between general proof and examples");
  const oldTail = prepared.slice(begin);
  const old = "W844MiddleSlice4_3.Prepared.run_eq";
  if (oldTail.split(old).length !== 31) throw Error("expected all thirty original signed checkpoints");
  return prepared.slice(0,begin) + "\n" + modules.map(s => "section\n"+clean(s)+"\nend\n").join("\n")
    + oldTail.replaceAll(old, "W844MiddleSlice4_3.Packed.run_eq");
}
if (require.main === module) {
  const fs = require("fs"), path = require("path");
  const read = p => fs.readFileSync(path.resolve(__dirname,p),"utf8");
  const name = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H3.lean";
  const result = addPacked(read("../stock/"+name),read("PackedCount.lean"),read("CountFilter.lean"),read("Shared.lean"),read("Packed4.lean"));
  if (result!==read(name)) throw Error("packed E4 H3 proof differs from the reviewed construction");
  console.log(JSON.stringify({bytes:Buffer.byteLength(result),checkpoints:30}));
}
